"""A persistent record of the candidates a frontier search evaluated.

`CandidateStore` is an append-only JSON-lines file: one line per evaluated
candidate (its fingerprint, source, point, status, verification ladder and
provenance), and one more line each time a later stage revises it (a
deferred deep check that lowers or refutes a find). The last line for a
fingerprint is its current record. A promising candidate's line also holds
its checks, so a find can be written out as a challenge-style document
(`CandidateStore.document`) without rebuilding it from its provenance.

The store serves three uses:

- **a run's finds outlive the run**: `finds` lists them from the file, with
  or without the search object. It lists every candidate whose current
  status is ``promising``, including one a later find displaced; the
  search's own ``found`` is the frontier of them;
- **runs share work**: ``FrontierSearch(..., store=store, skip_stored=True)``
  counts a candidate an earlier run evaluated as ``duplicate``;
- **lineage**: every record names its parent where the source gave one.

``skip_stored`` is off by default because a stored status was decided
against the board snapshot and search settings of the run that wrote it. A
board only grows, so ``dominated`` stays true, but a candidate an earlier
run left ``unmeasured`` or ``superseded`` is not looked at again.

Search control only: a stored ``d`` is the upper bound the search held when
it wrote the line, a stored status is a prediction's status, and nothing
here is evidence about a distance. A line killed mid-write is skipped on
load, and the next record starts on a line of its own.

**Resumed runs.** A run resumed from a checkpoint
(`machine.search_checkpoint`) evaluates again the candidates it evaluated
between its last checkpoint and the kill, and appends their lines again.
The last line for a fingerprint wins, so the current records stay correct,
but ``report()["lines"]`` counts the repeated lines too.
"""

import json
import os

from machine.search_lower_bounds import lower_fields

STORED_KEYS = ("deep_distance", "verified_distance", "highest_stage", "contradiction",
               "headroom", "lineage")


def _jsonable(value):
    try:
        json.dumps(value)
        return value
    except (TypeError, ValueError):
        return json.loads(json.dumps(value, default=str))


def challenge_checks(state):
    """The checks of ``state`` on qubits ``0 .. n-1``, in its qubit order."""
    return state.to_challenge_checks(relabel={q: i for i, q in enumerate(state.Q)})


class CandidateStore:
    """The JSON-lines store at ``path`` (created on the first record).

    ``run`` labels the lines this object writes, so a file shared by several
    runs says which wrote what.
    """

    def __init__(self, path, *, run=None):
        self.path = path
        self.run = run
        self._latest = {}
        self._lines = 0
        self.skipped_lines = 0
        # A writer killed mid-line leaves no trailing newline: the first
        # record this object appends starts a new line, so it is not glued
        # to the partial one (which stays counted in ``skipped_lines``).
        self._needs_newline = False
        if os.path.exists(path):
            with open(path, "rb") as fh:
                fh.seek(0, os.SEEK_END)
                if fh.tell():
                    fh.seek(-1, os.SEEK_END)
                    self._needs_newline = fh.read(1) != b"\n"
            with open(path) as fh:
                for line in fh:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        record = json.loads(line)
                        digest = record["digest"]
                    except (ValueError, KeyError, TypeError):
                        self.skipped_lines += 1
                        continue
                    self._latest[digest] = record
                    self._lines += 1

    def __len__(self):
        return len(self._latest)

    def __contains__(self, digest):
        return digest in self._latest

    def digests(self):
        """The fingerprints of every stored candidate."""
        return set(self._latest)

    def get(self, digest):
        return self._latest.get(digest)

    def record(self, candidate, status, *, revision=False):
        """Append the current record of an evaluated ``candidate``.

        Returns the record, or ``None`` for a candidate the search dropped
        before fingerprinting it (it has no ``digest``)."""
        digest = candidate.get("digest")
        if digest is None:
            return None
        point = candidate.get("point") or (candidate["state"].n(), candidate["state"].k(),
                                           None, candidate["state"].w())
        provenance = candidate.get("provenance") or {}
        record = {
            "digest": digest, "source": candidate.get("source"), "status": status,
            "n": point[0], "k": point[1], "d": point[2], "w": point[3],
            "d_status": candidate.get("d_status"),
            "parent": provenance.get("parent"),
            "provenance": _jsonable(provenance),
            "ladder": _jsonable(candidate.get("ladder")),
        }
        for key in STORED_KEYS:
            if candidate.get(key) is not None:
                record[key] = _jsonable(candidate[key])
        # Only for a ledger with a nonzero lower endpoint, with its inputs.
        record.update(lower_fields(candidate.get("ledger"), point[2]))
        if status == "promising":
            record["checks"] = challenge_checks(candidate["state"])
        if revision:
            record["revision"] = True
        if self.run is not None:
            record["run"] = self.run
        line = json.dumps(record, sort_keys=True)
        with open(self.path, "a") as fh:
            if self._needs_newline:
                fh.write("\n")
                self._needs_newline = False
            fh.write(line + "\n")
            fh.flush()
        # Keep what a later load would read (lists, not tuples).
        record = json.loads(line)
        self._latest[digest] = record
        self._lines += 1
        return record

    def revise(self, candidate, status):
        """Append a revision of a stored candidate (a later stage's answer)."""
        return self.record(candidate, status, revision=True)

    def finds(self):
        """The current records with status ``promising``, in file order."""
        return [record for record in self._latest.values()
                if record["status"] == "promising"]

    def counts(self):
        """How many current records hold each status."""
        out = {}
        for record in self._latest.values():
            out[record["status"]] = out.get(record["status"], 0) + 1
        return dict(sorted(out.items()))

    @staticmethod
    def document(record):
        """A stored find as a challenge-style document.

        ``distance.d`` is the search's upper bound for the find: a
        prediction for the challenge's own checks, not a result."""
        if "checks" not in record:
            raise KeyError("only a promising record holds its checks")
        return {"n": record["n"], "k": record["k"], "checks": record["checks"],
                "distance": {"d": record["d"]},
                "provenance": record.get("provenance"),
                "d_status": record.get("d_status")}

    def report(self):
        return {"path": self.path, "candidates": len(self._latest),
                "lines": self._lines, "skipped_lines": self.skipped_lines,
                "by_status": self.counts()}
