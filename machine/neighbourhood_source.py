"""A board-seeded neighbourhood source and a sound reachability prune.

Board entries of the two-block group-algebra families (`L-GROUP-ALGEBRA`:
bivariate bicycle, cyclic generalized bicycle, and the two-block codes over
metacyclic, affine, dihedral, dicyclic and small groups) are rebuilt from
their recorded construction, and the codes one move away from each are
proposed to `machine.frontier_search.FrontierSearch`.

**Rebuilding a parent.** `rebuild_parent` reads the entry's construction
text (``provenance.construction``) for a group and the two supports ``a`` and
``b``, builds the two-block code with `constructors.two_block_code`, and
keeps the presentation only when the rebuilt ``(n, k)`` equals the entry's
and the check weight agrees. It also records whether the rebuilt rows span
the entry's rows in both sectors (``checks_match``): when they do the
presentation is the entry's own code; when they do not, it is a code with the
entry's ``(n, k, w)`` written in another qubit order or convention, and the
neighbours are neighbours of that presentation. An entry whose text names no
usable presentation is tried once more from its own checks: when its X rows
form one orbit of the translations of an abelian group ``Z_l1 x ... x Z_lr``
in the qubit order of the file, the presentation is read off the first row.
`load_parents` reports, per board family, how many entries rebuilt and why
the others did not.

**Neighbours.** `neighbours` lists the one-term replacements (one term of
``a`` or of ``b`` replaced by a group element not in it), optionally the
one-term deletions (one term dropped, which lowers the check weight by one)
and a sample of two-term replacements. Over an abelian group the pairs
``(a, b)`` and ``(a + g, b + g)`` give the same row space, so a neighbour is
listed once per joint translation class. A neighbour with ``k = 0`` is
dropped. Each candidate's provenance names its parent entry
(``codes/<slug>.json``), the parent's presentation and the move, so a staged
child carries the parent link the board's lineage rule asks for.

**Targeting.** ``mode="frontier"`` ranks the neighbours of a
parent by the board threshold `reach_threshold` relative to the parent's
distance; ``mode="same-d"`` keeps only the neighbours that would enter the
board at the parent's own distance: ``k`` above the parent's at no larger
check weight, or the parent's ``k`` at a smaller check weight, and in both
cases a threshold at most the parent's ``d``. That targets the cells a
leader-driven search skips, as [[252,10,23]] entered beside [[252,8,23]].

**Sound reachability prune.** `reach_threshold` gives, for a
candidate ``(n, k, w)``, the smallest ``d*`` at which no board entry is at
least as good on every axis (`v033_campaign_pilot.board_strict_improvement`).
`reach_prune` probes the candidate with information-set sampling
(`witness_search.information_set_witness`) at a low depth and deepens along
`depth_schedule`, whose total grows with ``n`` and ``d*``
(`screening_trials`). The candidate is dropped as soon as a validated
witness lighter than ``d*`` is found. That is sound: a witness is a logical
operator, so the true distance is at most its weight, and more trials can
only lower an upper bound. A candidate that survives every stage is **not**
shown to reach ``d*``: its ``d_upper`` is an upper bound, never a lower
bound, and a survivor is a prediction. The witnesses found are returned and
put into the candidate's ledger through the consumer's transport, so staging
loses nothing.

Search control only: no constructor distance cell is read, no ledger lower
endpoint is raised, and nothing here supplies a distance value without its
support (the rule `W13` of `spec/CLAIMS.md`).
"""

import ast
import itertools
import json
import hashlib
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
import warnings

from machine.board import board_items, entry_axes
from machine.connectivity import board_connected
from machine.constructors import two_block_code
from machine.intervals import DistanceLedger, validate_witness
from machine.search_targets import note_off_target
from machine.search_targets import reach_threshold  # noqa: F401  (re-exported)
from machine.state import Malformed, NoDerivation, support_mask
from machine.witness_search import information_set_witness, witness_backend_name

# -- groups -------------------------------------------------------------------


def _abelian_info(orders):
    """Group info for ``Z_o1 x ... x Z_or`` in the form `two_block_code` takes."""
    orders = tuple(int(o) for o in orders)
    elements = [tuple(e) for e in itertools.product(*[range(o) for o in orders])]
    return {
        "kind": "abelian", "orders": orders, "elements": elements,
        "index": {g: i for i, g in enumerate(elements)},
        "identity": tuple(0 for _ in orders),
        "mul": lambda g, h, _o=orders: tuple((x + y) % o for x, y, o in zip(g, h, _o)),
        "inv": lambda g, _o=orders: tuple((-x) % o for x, o in zip(g, _o)),
    }


def _table_info(table):
    """Group info for a Cayley table on ``0..|G|-1`` with identity 0.

    The table is trusted to be a group (it comes from a presentation built
    here or from GAP); `two_block_code` would otherwise re-check
    associativity at cubic cost on every neighbour.
    """
    table = [list(row) for row in table]
    ell = len(table)
    identity = next(e for e in range(ell) if table[e][0] == 0 and table[0][e] == 0
                    and all(table[e][g] == g for g in range(ell)))
    inv = [0] * ell
    for g in range(ell):
        inv[g] = table[g].index(identity)
    return {
        "kind": "table", "orders": None, "elements": list(range(ell)),
        "index": {g: g for g in range(ell)}, "identity": identity,
        "table": table,
        "mul": lambda g, h, _t=table: _t[g][h],
        "inv": lambda g, _i=inv: _i[g],
    }


def metacyclic_table(m, n, r):
    """``Z_m x|_r Z_n``: elements ``x^i y^j`` at index ``i * n + j``, with
    ``y x y^-1 = x^r`` (so ``r^n = 1 mod m``)."""
    if pow(r, n, m) != 1 % m:
        raise Malformed("metacyclic action r=%d does not have order dividing %d mod %d"
                        % (r, n, m))
    powers = [pow(r, j, m) for j in range(n)]
    return [[((i1 + powers[j1] * i2) % m) * n + (j1 + j2) % n
             for i2 in range(m) for j2 in range(n)]
            for i1 in range(m) for j1 in range(n)]


def dihedral_table(N, layout="interleaved"):
    """``D_N`` of order ``2N``: ``r^i s^a``, at index ``2 i + a`` (interleaved)
    or ``a N + i`` (blocked)."""
    def idx(i, a):
        return 2 * i + a if layout == "interleaved" else a * N + i
    table = [[0] * (2 * N) for _ in range(2 * N)]
    for i1, a1, i2, a2 in itertools.product(range(N), range(2), range(N), range(2)):
        i = (i1 + (-1) ** a1 * i2) % N
        table[idx(i1, a1)][idx(i2, a2)] = idx(i, (a1 + a2) % 2)
    return table


def dicyclic_table(N, layout="interleaved"):
    """``Dic_N`` of order ``4N``: ``a^i b^j`` with ``a^(2N) = 1``,
    ``b^2 = a^N``, ``b a b^-1 = a^-1``; index ``2 i + j`` or ``j 2N + i``."""
    M = 2 * N

    def idx(i, j):
        return 2 * i + j if layout == "interleaved" else j * M + i
    table = [[0] * (2 * M) for _ in range(2 * M)]
    for i1, j1, i2, j2 in itertools.product(range(M), range(2), range(M), range(2)):
        i = i1 + (-1) ** j1 * i2
        j = j1 + j2
        if j == 2:
            i, j = i + N, 0
        table[idx(i1, j1)][idx(i2, j2)] = idx(i % M, j)
    return table


_GAP_CACHE = {}
# ``(order, ident) -> (source, version)``: where each table in `_GAP_CACHE`
# came from (``"cache"``, ``"gap"`` or ``"unavailable"``) and which GAP
# version's cache directory or process produced it.
_GAP_SOURCE = {}
_GAP_VERSION = {}
_SMALLGROUP = re.compile(r"SmallGroup\(\s*(\d+)\s*,\s*(\d+)\s*\)")
_VERSION_DIR = re.compile(r"gap-(.+)$")


def gap_available():
    return shutil.which("gap") is not None


def gap_version():
    """The installed GAP's version string (``gap --version``), or ``None``
    when GAP is not installed or does not report one. Read once per
    process."""
    if "version" not in _GAP_VERSION:
        version = None
        if gap_available():
            try:
                out = subprocess.run(["gap", "--version"], stdin=subprocess.DEVNULL,
                                     capture_output=True, text=True, timeout=30,
                                     check=False).stdout
                match = re.match(r"\s*GAP\s+(\S+)", out)
                version = match.group(1) if match else None
            except (OSError, subprocess.SubprocessError):
                version = None
        _GAP_VERSION["version"] = version
    return _GAP_VERSION["version"]


def gap_cache_dir():
    """Where tables are kept between processes: ``$CODE_CALCULUS_GAP_CACHE``,
    else ``code-calculus/gap-tables`` under the user's cache directory. Tables
    sit in one subdirectory per GAP version (``gap-<version>``), because the
    order of ``Elements(SmallGroup(o, i))`` is not promised across versions."""
    path = os.environ.get("CODE_CALCULUS_GAP_CACHE")
    if path:
        return path
    base = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
    return os.path.join(base, "code-calculus", "gap-tables")


def _version_key(version):
    return tuple((0, int(p)) if p.isdigit() else (1, p) for p in re.split(r"[.\-]", version))


def _version_dir(version):
    return os.path.join(gap_cache_dir(), "gap-" + re.sub(r"[^0-9A-Za-z._-]", "_", version))


def _cache_file(order, ident, version):
    return os.path.join(_version_dir(version), "%d-%d.json" % (order, ident))


def _cached_versions():
    """Version strings with a cache directory, newest first."""
    try:
        names = os.listdir(gap_cache_dir())
    except OSError:
        return []
    versions = [m.group(1) for m in map(_VERSION_DIR.match, names) if m]
    return sorted(versions, key=_version_key, reverse=True)


def _plausible_table(table, order):
    """Shape check: ``order`` permutation rows with identity 0. It does not
    check associativity."""
    full = set(range(order))
    return (isinstance(table, list) and len(table) == order
            and all(isinstance(row, list) and len(row) == order and set(row) == full
                    for row in table)
            and table[0] == list(range(order)))


def _associative(table):
    """``table[table[a][b]][c] == table[a][table[b][c]]`` for all ``a, b, c``:
    ``O(order^3)``, run once per table, when it is written."""
    for row_a in table:
        for b, ab in enumerate(row_a):
            if table[ab] != [row_a[x] for x in table[b]]:
                return False
    return True


def _cached_table(order, ident):
    """``(table, version)`` from the disk cache, or ``(None, None)``.

    With GAP installed only the installed version's directory is read; a
    table cached by another version is ignored. Without GAP the newest
    version that holds the table is read, and the version is reported."""
    if gap_available():
        version = gap_version()
        versions = [version] if version is not None else []
    else:
        versions = _cached_versions()
    for version in versions:
        try:
            with open(_cache_file(order, ident, version)) as fh:
                table = json.load(fh)
        except (OSError, ValueError, TypeError):
            continue
        if _plausible_table(table, order):
            return table, version
    return None, None


def _store_table(order, ident, table, version):
    """Write atomically under ``version``'s directory. A table that is not a
    group (associativity fails), an unknown version, or a cache that cannot
    be written is skipped; the table itself is still used in this process."""
    if version is None or not _associative(table):
        return False
    path = _cache_file(order, ident, version)
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), suffix=".tmp")
        with os.fdopen(fd, "w") as fh:
            json.dump(table, fh)
        os.replace(tmp, path)
    except OSError:
        return False
    return True


def _run_gap(keys, timeout):
    """``({key: table}, version)``: the tables one GAP process managed to
    write, and the ``GAPInfo.Version`` it reported (``None`` if it did not)."""
    tables, version = {}, None
    with tempfile.TemporaryDirectory() as tmp:
        version_path = os.path.join(tmp, "version.txt")
        paths = {key: os.path.join(tmp, "%d-%d.txt" % key) for key in keys}
        script = ('PrintTo("%s", GAPInfo.Version);;\n' % version_path
                  + "".join('G:=SmallGroup(%d,%d);; els:=Elements(G);; '
                            'PrintTo("%s", MultiplicationTable(els));;\n'
                            % (key[0], key[1], paths[key]) for key in keys) + "QUIT;\n")
        try:
            subprocess.run(["gap", "-q", "-b"], input=script, text=True,
                           capture_output=True, timeout=timeout, check=False)
        except (OSError, subprocess.SubprocessError):
            pass  # keep whatever was written before the failure
        try:
            with open(version_path) as fh:
                version = fh.read().strip().strip('"') or None
        except OSError:
            version = None
        for key, path in paths.items():
            try:
                with open(path) as fh:
                    text = fh.read().replace("\\\n", "")
                table = [[v - 1 for v in row] for row in ast.literal_eval(text)]
            except (OSError, ValueError, SyntaxError, TypeError):
                continue
            if _plausible_table(table, key[0]):
                tables[key] = table
    return tables, version


def _record(key, table, source, version):
    _GAP_CACHE[key] = table
    _GAP_SOURCE[key] = (source if table is not None else "unavailable", version)


def prefetch_gap_tables(keys, *, timeout=120):
    """Fill the caches for ``(order, ident)`` pairs with one GAP process.

    GAP takes seconds to start, so one process per table dominates the cost
    of loading parents. A pair the batch misses is left for
    `gap_smallgroup_table` to try alone.
    """
    missing = []
    for key in sorted(set(keys)):
        if key in _GAP_CACHE:
            continue
        table, version = _cached_table(*key)
        if table is None:
            missing.append(key)
        else:
            _record(key, table, "cache", version)
    if not missing or not gap_available():
        return
    tables, version = _run_gap(missing, timeout + 2 * len(missing))
    version = version or gap_version()
    for key, table in tables.items():
        _record(key, table, "gap", version)
        _store_table(key[0], key[1], table, version)


def gap_smallgroup_table(order, ident, *, timeout=120):
    """The Cayley table of GAP's ``Elements(SmallGroup(order, ident))``
    (0-based), or ``None`` when it is not cached and GAP is not installed or
    fails. Failures are not written to disk. `gap_table_provenance` says
    where each table came from."""
    key = (order, ident)
    if key in _GAP_CACHE:
        return _GAP_CACHE[key]
    table, version = _cached_table(order, ident)
    source = "cache"
    if table is None and gap_available():
        tables, version = _run_gap([key], timeout)
        version = version or gap_version()
        table, source = tables.get(key), "gap"
        if table is not None:
            _store_table(order, ident, table, version)
    _record(key, table, source, version)
    return table


def gap_table_provenance(keys):
    """A report of where the tables for ``keys`` came from: counts by source
    (``from_cache``, ``from_gap``, ``unavailable``), the cache directory and
    installed GAP version in use, and per table ``"o-i": [source, version]``.
    Two runs whose parent sets differ can be told apart by it."""
    tables, counts = {}, {"from_cache": 0, "from_gap": 0, "unavailable": 0}
    for key in sorted(set(keys)):
        source, version = _GAP_SOURCE.get(key, ("unavailable", None))
        counts["unavailable" if source == "unavailable" else "from_" + source] += 1
        tables["%d-%d" % key] = [source, version]
    return dict(counts, cache_dir=gap_cache_dir(), gap_available=gap_available(),
                gap_version=gap_version(), tables=tables)


# -- presentations -------------------------------------------------------------


def presentation_json(presentation):
    """A JSON-serializable copy of a presentation (no group tables)."""
    return {key: (list(map(list, value)) if key in ("a", "b") and value
                  and isinstance(value[0], tuple) else
                  list(value) if key in ("a", "b", "orders") else value)
            for key, value in presentation.items() if key != "info"}


def build_presentation(presentation):
    """The `CodeState` of a presentation (``two_block_code``)."""
    state, _ = two_block_code(presentation["info"], list(presentation["a"]),
                              list(presentation["b"]))
    return state


_POLY_NAME = r"(?<![A-Za-z_])(A|B|a|b|f|g)\s*(?:\(\s*x\s*(?:,\s*y\s*)?\))?\s*=\s*"
_POLY_BODY = r"([0-9xy^{}\-+ ]+)"
_MONO = re.compile(r"^(?:(1)|(?:x(?:\^\{?(-?\d+)\}?)?)?\s*\*?\s*(?:y(?:\^\{?(-?\d+)\}?)?)?)$")


def _parse_poly(body):
    """Monomials ``(i, j)`` of a polynomial in x and y, or ``None``."""
    terms = []
    for token in body.split("+"):
        token = token.strip()
        if not token:
            if terms:
                break
            continue
        match = _MONO.match(token)
        if not match or (not match.group(1) and "x" not in token and "y" not in token):
            break
        if match.group(1):
            terms.append((0, 0))
            continue
        i = 0 if "x" not in token else int(match.group(2) or 1)
        j = 0 if "y" not in token else int(match.group(3) or 1)
        terms.append((i, j))
    return terms or None


def _int_list(text):
    return [int(v) for v in re.findall(r"-?\d+", text)]


def parse_supports(text):
    """Candidate ``(a, b, kind)`` support pairs named in a construction text.

    ``kind`` is ``"monomial"`` for exponent pairs ``(i, j)`` of ``x^i y^j``
    and ``"index"`` for element indices.
    """
    out = []
    # build_bb(l, m, [(i, j), ...], [(i, j), ...]) and A_terms=[[i, j], ...].
    for match in re.finditer(r"build_bb\(\s*(?:l\s*=\s*)?\d+\s*,\s*(?:m\s*=\s*)?\d+\s*,"
                             r"\s*(?:A_terms\s*=\s*)?(\[[^\]]*\]\]|\[[^\]]*\)\])\s*,"
                             r"\s*(?:B_terms\s*=\s*)?(\[[^\]]*\]\]|\[[^\]]*\)\])", text):
        try:
            a = [tuple(t) for t in ast.literal_eval(match.group(1))]
            b = [tuple(t) for t in ast.literal_eval(match.group(2))]
            out.append((a, b, "monomial"))
        except (ValueError, SyntaxError, TypeError):
            pass
    polys = {}
    for match in re.finditer(_POLY_NAME + _POLY_BODY, text):
        name, body = match.group(1), match.group(2)
        if not re.search(r"[xy1]", body):
            continue
        terms = _parse_poly(body)
        if terms and name not in polys and ("x" in body or "y" in body):
            polys[name] = terms
    for left, right in (("A", "B"), ("a", "b"), ("f", "g")):
        if left in polys and right in polys:
            out.append((polys[left], polys[right], "monomial"))
    # e-numbered elements: a = e0 + e6 + e66.
    enum = {}
    for match in re.finditer(r"(?<![A-Za-z_])([ab])\s*=\s*(e\d+(?:\s*\+\s*e\d+)*)", text):
        enum.setdefault(match.group(1), _int_list(match.group(2)))
    if "a" in enum and "b" in enum:
        out.append((enum["a"], enum["b"], "index"))
    # Index or exponent lists: a=[...], a = {...}, exponents [...].
    lists = {}
    for match in re.finditer(r"(?<![A-Za-z_])(?:left-support\s+|right-support\s+)?([ab])"
                             r"\s*(?:=|:)\s*[\[{]([-\d,\s]+)[\]}]", text):
        lists.setdefault(match.group(1), _int_list(match.group(2)))
    if "a" in lists and "b" in lists:
        out.append((lists["a"], lists["b"], "index"))
    exps = re.findall(r"exponents\s*\[([-\d,\s]+)\]", text)
    if len(exps) >= 2:
        out.append((_int_list(exps[0]), _int_list(exps[1]), "index"))
    seen, unique = set(), []
    for a, b, kind in out:
        key = (tuple(a), tuple(b), kind)
        if key not in seen:
            seen.add(key)
            unique.append((list(a), list(b), kind))
    return unique


def _factorizations(ell, max_factors=3):
    """Ordered factorizations of ``ell`` into at most ``max_factors``
    factors above 1 (``(ell,)`` first)."""
    out = [(ell,)]
    if max_factors < 2:
        return out
    for d in range(2, ell):
        if ell % d == 0:
            for rest in _factorizations(ell // d, max_factors - 1):
                out.append((d,) + rest)
    return out


def _abelian_label(orders):
    if len(orders) == 1:
        return "cyclic"
    if len(orders) == 2:
        return "bivariate-bicycle"
    return "abelian"


def _named_orders(text):
    """Abelian orders ``(l, m)`` the text names."""
    pats = [r"Z_\{?(\d+)\}?\s*(?:x|×|\\times)\s*Z_\{?(\d+)\}?",
            r"(?<![A-Za-z])C_?(\d+)\s*(?:x|×)\s*C_?(\d+)(?!\s*:)",
            r"x\^\{?(\d+)\}?\s*-\s*1\s*,\s*y\^\{?(\d+)\}?\s*-\s*1",
            r"x\^\{?(\d+)\}?\s*\+\s*1\s*,\s*y\^\{?(\d+)\}?\s*\+\s*1",
            r"build_bb\(\s*(?:l\s*=\s*)?(\d+)\s*,\s*(?:m\s*=\s*)?(\d+)",
            r"lattice\s*\((\d+)\s*,\s*(\d+)\)"]
    out = []
    for pat in pats:
        for match in re.finditer(pat, text):
            pair = (int(match.group(1)), int(match.group(2)))
            if pair not in out:
                out.append(pair)
    return out


def _metacyclic_params(text, ell):
    """``(label, m, n, r)`` candidates for a metacyclic or affine group."""
    found = []
    for match in re.finditer(r"metacyclic\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", text):
        found.append((int(match.group(1)), int(match.group(2)), [int(match.group(3))]))
    rs = [int(v) for v in re.findall(r"(?:action\s+)?(?<![A-Za-z])r\s*=\s*(\d+)", text)]
    rs += [int(v) for v in re.findall(r"->\s*(\d+)\^j", text)]
    rs += [int(v) for v in re.findall(r"y\s*x\s*y\^-1\s*=\s*x\^(\d+)", text)]
    for match in re.finditer(
            r"[CZ]_?\{?(\d+)\}?\s*(?:semidirect|:|\|x|x\|)\s*(?:_\{?(\d+)\}?\s*)?"
            r"[CZ]_?\{?(\d+)\}?", text):
        m, n = int(match.group(1)), int(match.group(3))
        local = [int(match.group(2))] if match.group(2) else []
        found.append((m, n, local + rs))
    for match in re.finditer(r"Aff\(\s*F_\{?(\d+)\}?\s*\)|affine group of F_\{?(\d+)\}?", text):
        q = int(match.group(1) or match.group(2))
        found.append((q, q - 1, rs))
    out, seen = [], set()
    label = "affine" if re.search(r"Aff\(|affine", text, re.I) else "metacyclic"
    for m, n, r_list in found:
        if m * n != ell:
            continue
        candidates = [r for r in r_list if 1 < r < m and pow(r, n, m) == 1]
        if not candidates:
            candidates = [r for r in range(2, m) if pow(r, n, m) == 1
                          and (label != "affine" or _order_mod(r, m) == n)][:64]
        extra = []
        for r in candidates:
            try:
                extra.append(pow(r, -1, m))
            except ValueError:
                pass
        for r in candidates + extra:
            if (m, n, r) not in seen:
                seen.add((m, n, r))
                out.append((label, m, n, r))
    return out


def _order_mod(r, m):
    x, k = r % m, 1
    while x != 1 % m and k <= m:
        x, k = (x * r) % m, k + 1
    return k


def group_candidates(text, ell, *, use_gap=True):
    """``(family, label, info_factory, kind, named)`` groups of order
    ``ell`` the text points at. ``kind`` is ``"abelian"`` or ``"table"``;
    ``named`` is false for a guessed abelian factorization, whose rebuild
    `rebuild_parent` accepts only when it reproduces the entry's rows."""
    out = []
    lower = text.lower()
    nonabelian_named = bool(re.search(
        r"semidirect|metacyclic|dihedral|dicyclic|quaternion|aff\(|affine|"
        r"nonabelian|non-abelian|x\||\|x|SmallGroup", text, re.I))
    for label, m, n, r in _metacyclic_params(text, ell):
        out.append((label, "Z_%d x|_%d Z_%d" % (m, r, n),
                    lambda m=m, n=n, r=r: metacyclic_table(m, n, r), "table", True))
    if "dihedral" in lower:
        for match in re.finditer(r"D_?\{?(\d+)\}?", text):
            N = int(match.group(1))
            for rot in (N, N // 2):
                if rot and 2 * rot == ell:
                    for layout in ("interleaved", "blocked"):
                        out.append(("dihedral", "D_%d (%s)" % (rot, layout),
                                    lambda N=rot, lay=layout: dihedral_table(N, lay),
                                    "table", True))
    if "dicyclic" in lower or "quaternion" in lower:
        for match in re.finditer(r"Dic_?\{?(\d+)\}?", text):
            N = int(match.group(1))
            for half in (N, N // 2):
                if half and 4 * half == ell:
                    for layout in ("interleaved", "blocked"):
                        out.append(("dicyclic", "Dic_%d (%s)" % (half, layout),
                                    lambda N=half, lay=layout: dicyclic_table(N, lay),
                                    "table", True))
    named = [pair for pair in _named_orders(text) if pair[0] * pair[1] == ell]
    for orders in named:
        out.append((_abelian_label(orders), "Z_%d x Z_%d" % orders,
                    lambda o=orders: _abelian_info(o), "abelian", True))
    says_abelian = re.search(r"(?<!non)(?<!non-)\babelian|\bcyclic group|"
                             r"bivariate|generalized.bicycle|circulant", lower)
    if not nonabelian_named or says_abelian:
        cyclic_named = bool(re.search(
            r"(?:[CZ]_?\{?%d\}?(?!\d)|x\^\{?%d\}?\s*[-+]\s*1|circulant size %d)"
            % (ell, ell, ell), text))
        out.append(("cyclic", "Z_%d" % ell, lambda: _abelian_info((ell,)), "abelian",
                    cyclic_named))
        for orders in _factorizations(ell, 2)[1:]:
            if orders not in named:
                out.append(("bivariate-bicycle", "Z_%d x Z_%d" % orders,
                            lambda o=orders: _abelian_info(o), "abelian", False))
    # GAP tables last: the slowest to build.
    for match in _SMALLGROUP.finditer(text):
        order, ident = int(match.group(1)), int(match.group(2))
        if order == ell and use_gap:
            out.append(("smallgroup", "SmallGroup(%d,%d)" % (order, ident),
                        lambda o=order, i=ident: gap_smallgroup_table(o, i), "table", True))
    return out


def _terms_for(info, support, kind):
    """``support`` as group elements of ``info``, or ``None``."""
    if info["kind"] == "abelian":
        orders = info["orders"]
        if kind == "monomial":
            if len(orders) == 1:
                if any(j for _, j in support):
                    return None
                return [(i % orders[0],) for i, _ in support]
            if len(orders) != 2:
                return None
            return [(i % orders[0], j % orders[1]) for i, j in support]
        size = len(info["elements"])
        if any(not 0 <= v < size for v in support):
            if len(orders) == 1:
                return [(v % orders[0],) for v in support]
            return None
        return [info["elements"][v] for v in support]
    if kind != "index":
        return None
    size = len(info["elements"])
    if any(not 0 <= v < size for v in support):
        return None
    return list(support)


def _rank(masks):
    basis = {}
    for v in masks:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def _same_rowspace(state, entry):
    """Whether the state's rows and the entry's checks span the same spaces."""
    checks = entry.get("checks") or {}
    for side in "XZ":
        mine = [row.mask for row in state.sector_rows(side)]
        theirs = [support_mask(s) for s in checks.get(side, ())]
        r = _rank(mine)
        if r != _rank(theirs) or r != _rank(mine + theirs):
            return False
    return True


def _construction_text(entry):
    prov = entry.get("provenance") or {}
    return " ".join(str(v) for v in (prov.get("construction"), entry.get("name")) if v)


TWO_BLOCK_FAMILIES = ("generalized-bicycle", "bivariate-bicycle", "2bga-nonabelian",
                      "2bga-coset", "multivariate-bicycle")


def _translation_perm(orders, g):
    elements = list(itertools.product(*[range(o) for o in orders]))
    index = {e: i for i, e in enumerate(elements)}
    return [index[tuple((x + y) % o for x, y, o in zip(e, g, orders))] for e in elements]


def detect_abelian_presentation(entry, *, max_factors=3):
    """A presentation read from the entry's checks, or ``None``.

    Tries every ordered factorization ``Z_l1 x ... x Z_lr`` of ``n / 2``
    (``r <= max_factors``) in the mixed-radix qubit order of each block, and
    accepts one when the X rows are closed under the unit translations; the
    supports are read off the first X row (taken as the row of the identity,
    which changes the pair only by a joint translation).
    """
    n = entry.get("n")
    checks = entry.get("checks") or {}
    xs = checks.get("X") or []
    if not isinstance(n, int) or n % 2 or not xs:
        return None
    ell = n // 2
    if len(xs) < ell:
        return None
    rows = {support_mask(s) for s in xs}
    first = sorted(xs[0])
    for orders in _factorizations(ell, max_factors):
        closed = True
        for t in range(len(orders)):
            unit = tuple(1 if u == t else 0 for u in range(len(orders)))
            perm = _translation_perm(orders, unit)
            moved = 0
            for q in first:
                moved |= 1 << (perm[q] if q < ell else ell + perm[q - ell])
            if moved not in rows:
                closed = False
                break
        if not closed:
            continue
        info = _abelian_info(orders)
        elements = info["elements"]
        a = [info["inv"](elements[q]) for q in first if q < ell]
        b = [info["inv"](elements[q - ell]) for q in first if q >= ell]
        if not a or not b:
            continue
        yield {"family": _abelian_label(orders),
               "group": "x".join("Z_%d" % o for o in orders),
               "orders": orders, "info": info, "a": tuple(a), "b": tuple(b)}


def _primitive_root_mod(p):
    for g in range(2, p):
        seen = {1}
        x = 1
        for _ in range(p - 1):
            x = x * g % p
            seen.add(x)
        if len(seen) == p:
            return g
    return None


def _blind_group_infos(ell):
    """Nonabelian candidate group infos of order ``ell`` (no text hints):
    dihedral and dicyclic in both layouts, metacyclic actions (capped),
    and affine AGL(1,q) for prime q with q(q-1) = ell."""
    out = []
    if ell % 2 == 0 and ell // 2 >= 2:
        for layout in ("interleaved", "blocked"):
            out.append(("dihedral", "D_%d (%s)" % (ell // 2, layout),
                        _table_info(dihedral_table(ell // 2, layout))))
    if ell % 4 == 0:
        for layout in ("interleaved", "blocked"):
            out.append(("dicyclic", "Dic_%d (%s)" % (ell // 4, layout),
                        _table_info(dicyclic_table(ell // 4, layout))))
    meta = []
    for m in range(2, ell):
        if ell % m:
            continue
        nn = ell // m
        if nn < 2:
            continue
        for r in range(2, m):
            if pow(r, nn, m) == 1 % m:
                meta.append((m, nn, r))
    for m, nn, r in meta[:24]:
        try:
            out.append(("metacyclic", "Z_%d x|_%d Z_%d" % (m, r, nn),
                        _table_info(metacyclic_table(m, nn, r))))
        except (Malformed, ValueError):
            continue
    for q in range(2, int(ell ** 0.5) + 2):
        if q * (q - 1) == ell and all(q % d for d in range(2, int(q ** 0.5) + 1)):
            g = _primitive_root_mod(q)
            if g is not None:
                try:
                    out.append(("affine", "Aff(F_%d)" % q,
                                _table_info(metacyclic_table(q, q - 1, g))))
                except (Malformed, ValueError):
                    pass
            break
    return out


def detect_nonabelian_presentation(entry, *, use_gap=True):
    """Presentations over nonabelian groups read from the entry's checks.

    Candidates are the groups the construction text names
    (`group_candidates`, GAP small groups included) followed by blind
    dihedral/dicyclic/metacyclic/affine groups of order n/2. A candidate
    passes a closure prefilter — left halves closed under right
    translations, right halves under left translations (the two halves
    of an X row are a^-1*h and h*b^-1) — and each X row is then tried
    as the identity anchor, yielding supports in both involution
    variants. The caller verifies by rebuilding and comparing row
    spaces, so a yielded presentation is only ever accepted exactly.
    """
    n = entry.get("n")
    checks = entry.get("checks") or {}
    xs = checks.get("X") or []
    if not isinstance(n, int) or n % 2 or not xs:
        return
    ell = n // 2
    if len(xs) < ell:
        return
    low = (1 << ell) - 1
    masks = [support_mask(s) for s in xs]
    left_rows = {m & low for m in masks}
    right_rows = {m >> ell for m in masks}
    first = sorted(xs[0])
    first_left = [q for q in first if q < ell]
    first_right = [q - ell for q in first if q >= ell]
    if not first_left or not first_right:
        return
    candidates = []
    seen = set()
    for family, label, factory, kind, _named in group_candidates(
            _construction_text(entry), ell, use_gap=use_gap):
        if label in seen:
            continue
        seen.add(label)
        try:
            made = factory()
            info = made if kind == "abelian" else _table_info(made)
        except (Malformed, ValueError):
            continue
        candidates.append((family, label, info))
    for family, label, info in _blind_group_infos(ell):
        if label not in seen:
            seen.add(label)
            candidates.append((family, label, info))
    for family, label, info in candidates:
        elements, mul, inv = info["elements"], info["mul"], info["inv"]
        index = info["index"]
        closed = True
        for g in elements:
            moved = 0
            for q in first_left:
                moved |= 1 << index[mul(elements[q], g)]
            if moved not in left_rows:
                closed = False
                break
            moved = 0
            for q in first_right:
                moved |= 1 << index[mul(g, elements[q])]
            if moved not in right_rows:
                closed = False
                break
        if not closed:
            continue
        for anchor in xs:
            left = [elements[q] for q in sorted(anchor) if q < ell]
            right = [elements[q - ell] for q in sorted(anchor) if q >= ell]
            if not left or not right:
                continue
            for a, b in ((tuple(inv(x) for x in left), tuple(inv(x) for x in right)),
                         (tuple(left), tuple(right))):
                yield {"family": family, "group": label, "info": info,
                       "a": a, "b": b}


def rebuild_parent(entry, slug=None, *, use_gap=True, max_tries=96,
                   detect_from_checks=True):
    """``(parent, reason)``: the rebuilt parent dict, or ``None`` and why.

    The parent dict carries ``slug``, ``point`` (the entry's ``(n, k, d, w)``),
    ``presentation`` (with the group ``info``), ``state``, ``rebuilt_from``
    (``"construction text"`` or ``"check matrix"``), and ``checks_match``.
    """
    axes = entry_axes(entry)
    if axes is None:
        return None, "not a CSS entry with (n, k, d)"
    n, k, d, w = axes
    if n % 2:
        return None, "odd n: not a two-block code"
    ell = n // 2
    text = _construction_text(entry)
    supports = parse_supports(text)
    fallback = None
    tries = 0
    reason = "no supports in construction text" if not supports else None
    if supports:
        groups = group_candidates(text, ell, use_gap=use_gap)
        if not groups:
            reason = "no group of order n/2 named in construction text"
        any_built = False
        for family, label, factory, kind, named in groups:
            info = None
            for a_raw, b_raw, skind in supports:
                if tries >= max_tries:
                    break
                if info is None:
                    try:
                        table_or_info = factory()
                    except (Malformed, ValueError):
                        table_or_info = None
                    if table_or_info is None:
                        reason = reason or "group %s unavailable (GAP not installed?)" % label
                        break
                    info = table_or_info if kind == "abelian" else _table_info(table_or_info)
                variants = [(a_raw, b_raw)]
                if "nonidentity" in text.lower():
                    variants = [([0] + list(a_raw), [0] + list(b_raw)),
                                ([0] + [v - 1 for v in a_raw], [0] + [v - 1 for v in b_raw])]
                for av, bv in variants:
                    a = _terms_for(info, av, skind)
                    b = _terms_for(info, bv, skind)
                    if a is None or b is None or len(set(a)) != len(a) or len(set(b)) != len(b):
                        continue
                    for a2, b2 in ((a, b), ([info["inv"](g) for g in a],
                                            [info["inv"](g) for g in b])):
                        tries += 1
                        pres = {"family": family, "group": label, "info": info,
                                "a": tuple(a2), "b": tuple(b2)}
                        if kind == "abelian":
                            pres["orders"] = info["orders"]
                        try:
                            state = build_presentation(pres)
                        except (Malformed, NoDerivation):
                            continue
                        any_built = True
                        if state.n() != n or state.k() != k or state.w() != w:
                            continue
                        if _same_rowspace(state, entry):
                            return _parent(slug, axes, pres, state, "construction text",
                                           True), None
                        if fallback is None and named:
                            fallback = (pres, state)
        if fallback is not None:
            return _parent(slug, axes, fallback[0], fallback[1], "construction text",
                           False), None
        if any_built:
            reason = "rebuilt (n, k, w) does not match the entry"
    if detect_from_checks:
        for pres in detect_abelian_presentation(entry):
            try:
                state = build_presentation(pres)
            except (Malformed, NoDerivation):
                continue
            if (state.n(), state.k(), state.w()) == (n, k, w) and _same_rowspace(state, entry):
                return _parent(slug, axes, pres, state, "check matrix", True), None
        for pres in detect_nonabelian_presentation(entry, use_gap=use_gap):
            try:
                state = build_presentation(pres)
            except (Malformed, NoDerivation):
                continue
            if (state.n(), state.k(), state.w()) == (n, k, w) and _same_rowspace(state, entry):
                return _parent(slug, axes, pres, state, "check matrix", True), None
    if reason == "no supports in construction text" and detect_from_checks:
        reason = "no supports in construction text, checks not an abelian orbit"
    return None, reason or "no presentation rebuilt"


def _parent_identity(parent):
    """``[slug, digest]`` identifying a parent by slug *and* presentation.

    The digest covers the point and the presentation's family/group/
    supports, so an entry revised in place (same slug, different
    checks) does not silently inherit the old entry's source position
    on a rebind: it matches only when both parts agree.
    """
    pres = parent.get("presentation") or {}
    info = pres.get("info") or {}
    raw = repr((parent.get("point"), pres.get("family"), pres.get("group"),
                info.get("kind"), info.get("orders"), pres.get("a"), pres.get("b")))
    return [parent.get("slug"), hashlib.sha256(raw.encode()).hexdigest()[:16]]


def _parent(slug, axes, presentation, state, rebuilt_from, checks_match):
    return {"slug": slug, "point": axes, "presentation": presentation, "state": state,
            "rebuilt_from": rebuilt_from, "checks_match": checks_match,
            "family": presentation["family"]}


def frontier_entries(items):
    """The board items whose point no other entry strictly dominates."""
    from machine.board import point_dominated
    points = [entry_axes(entry) for _, entry in items]
    board = [p for p in points if p is not None]
    return [(slug, entry) for (slug, entry), p in zip(items, points)
            if p is not None and not point_dominated(p, board)]


def load_parents(board, *, families=TWO_BLOCK_FAMILIES, max_n=None, slugs=None,
                 frontier_only=False, use_gap=True, limit=None,
                 presentation_families=None):
    """Rebuild the two-block parents of a board snapshot.

    Returns ``(parents, report)``; ``report[family]`` counts the entries
    considered, rebuilt (and of those, how many reproduce the entry's rows
    exactly), and the skipped ones by reason. With ``use_gap``,
    ``report["gap_tables"]`` records where the GAP small-group tables came
    from (`gap_table_provenance`): the parent set depends on whether GAP is
    installed and on what the disk cache holds. ``families`` filters on the
    entry's ``family`` field (``None``: every family).
    ``presentation_families`` filters on the rebuilt presentation's family
    (``parent["family"]``: ``cyclic``, ``bivariate-bicycle``, ``abelian``,
    ``smallgroup``, ...; ``None``: every presentation). Filtered parents
    still count as rebuilt in the report, with the skip reason
    ``presentation family filtered``.
    """
    items = board_items(board)
    if frontier_only:
        items = frontier_entries(items)
    selected = []
    for slug, entry in items:
        if not isinstance(entry, dict) or entry.get("code_type") == "stabilizer":
            continue
        if slugs is not None and slug not in slugs:
            continue
        family = entry.get("family") or "unknown"
        if families is not None and family not in families:
            continue
        n = entry.get("n")
        if max_n is not None and isinstance(n, int) and n > max_n:
            continue
        selected.append((slug, entry, family, n))
    gap_keys = set()
    if use_gap:
        gap_keys = {(int(order), int(ident)) for _, entry, _, n in selected
                    for order, ident in _SMALLGROUP.findall(_construction_text(entry))
                    if isinstance(n, int) and int(order) * 2 == n}
        prefetch_gap_tables(gap_keys)
    seen_before = set(_GAP_SOURCE)
    parents, report = [], {}
    for slug, entry, family, n in selected:
        stats = report.setdefault(family, {"considered": 0, "rebuilt": 0, "exact": 0,
                                           "by_presentation": {}, "skipped": {}})
        stats["considered"] += 1
        try:
            parent, reason = rebuild_parent(entry, slug, use_gap=use_gap)
        except (Malformed, NoDerivation, ValueError, KeyError, TypeError) as exc:
            parent, reason = None, "error: %s" % type(exc).__name__
        if parent is None:
            stats["skipped"][reason] = stats["skipped"].get(reason, 0) + 1
            continue
        stats["rebuilt"] += 1
        stats["exact"] += int(parent["checks_match"])
        fam = parent["family"]
        stats["by_presentation"][fam] = stats["by_presentation"].get(fam, 0) + 1
        if presentation_families is not None and fam not in presentation_families:
            reason = "presentation family filtered"
            stats["skipped"][reason] = stats["skipped"].get(reason, 0) + 1
            continue
        parents.append(parent)
        if limit is not None and len(parents) >= limit:
            break
    if use_gap:
        report["gap_tables"] = gap_table_provenance(
            gap_keys | (set(_GAP_SOURCE) - seen_before))
    return parents, report


# -- neighbours ----------------------------------------------------------------


def _canonical_abelian(info, a, b):
    """The least joint translate ``(a - t, b - t)`` over ``t`` in ``a``."""
    inv, mul = info["inv"], info["mul"]
    best = None
    for t in a:
        s = inv(t)
        key = (tuple(sorted(mul(g, s) for g in a)), tuple(sorted(mul(g, s) for g in b)))
        if best is None or key < best:
            best = key
    return best


def neighbours(presentation, *, moves=("replace",), two_term_samples=0, rng=None):
    """``(presentation, move)`` pairs one move from ``presentation``.

    ``moves`` holds ``"replace"`` (one term of ``a`` or ``b`` replaced by an
    element not in it) and ``"drop"`` (one term removed, when the support
    keeps a term). ``two_term_samples`` adds that many random two-term
    replacements (needs ``rng``). Over an abelian group the result is
    unique up to joint translation; the presentation itself is never listed.
    """
    info = presentation["info"]
    elements = info["elements"]
    abelian = info["kind"] == "abelian"
    a0, b0 = tuple(presentation["a"]), tuple(presentation["b"])

    def key(a, b):
        return _canonical_abelian(info, a, b) if abelian else (tuple(sorted(a)),
                                                               tuple(sorted(b)))
    seen = {key(a0, b0)}

    def emit(a, b, move):
        if not a or not b:
            return None
        k = key(a, b)
        if k in seen:
            return None
        seen.add(k)
        child = dict(presentation, a=tuple(a), b=tuple(b))
        return child, move

    sides = {"a": a0, "b": b0}

    def _interleave(side_gens):
        # Alternate between the sides so a consumer that reads only the
        # first chunk (see NeighbourhoodSource) sees moves on both
        # supports, not only on "a" (whose replacements alone are
        # |a| x (|G| - |a|) many). The emitted set is unchanged.
        iters = [iter(gen) for gen in side_gens]
        missing = object()
        for pair in itertools.zip_longest(*iters, fillvalue=missing):
            for out in pair:
                if out is not missing:
                    yield out

    if "replace" in moves:
        def _replacements(side):
            support = sides[side]
            present = set(support)
            for pos, old in enumerate(support):
                for new in elements:
                    if new in present:
                        continue
                    changed = support[:pos] + (new,) + support[pos + 1:]
                    a, b = (changed, b0) if side == "a" else (a0, changed)
                    out = emit(a, b, {"move": "one-term replacement", "side": side,
                                      "removed": old, "added": new})
                    if out:
                        yield out

        yield from _interleave([_replacements("a"), _replacements("b")])
    if "drop" in moves:
        def _deletions(side):
            support = sides[side]
            if len(support) < 2:
                return
            for pos, old in enumerate(support):
                changed = support[:pos] + support[pos + 1:]
                a, b = (changed, b0) if side == "a" else (a0, changed)
                out = emit(a, b, {"move": "one-term deletion", "side": side,
                                  "removed": old})
                if out:
                    yield out

        yield from _interleave([_deletions("a"), _deletions("b")])
    if two_term_samples and rng is not None:
        slots = [("a", i) for i in range(len(a0))] + [("b", i) for i in range(len(b0))]
        for _ in range(two_term_samples):
            if len(slots) < 2:
                break
            (s1, p1), (s2, p2) = rng.sample(slots, 2)
            new = {"a": list(a0), "b": list(b0)}
            removed = []
            ok = True
            for s, p in ((s1, p1), (s2, p2)):
                g = rng.choice(elements)
                if g in new[s]:
                    ok = False
                    break
                removed.append((s, new[s][p], g))
                new[s][p] = g
            if not ok:
                continue
            out = emit(tuple(new["a"]), tuple(new["b"]),
                       {"move": "two-term replacement",
                        "changes": [{"side": s, "removed": o, "added": g}
                                    for s, o, g in removed]})
            if out:
                yield out


# -- reachability prune --------------------------------------------------------


def screening_trials(n, d_star, *, base=200, reference_n=100, exponent=2.0,
                     reference_d=10, cap=60000):
    """The total information-set trials per sector for a candidate.

    ``base`` trials at ``n <= reference_n`` and ``d* <= reference_d``,
    growing as ``(n / reference_n) ** exponent`` and linearly in
    ``d* / reference_d``, at most ``cap``.

    Calibrated 2026-12-14 (`machine/experiments/screening_calibration.py`):
    against a 100,000-trial accelerated reference, the previous schedule
    (base 100, exponent 1.5, cap 20,000) overstated the lightest witness
    on 12% of sectors at n=100-199, 31% at 200-299 and 67% at 300-449
    (mean gap 4.6 weights in the top band). The constants here are that
    recalibration; this is a search-control schedule, not a guarantee.
    """
    scale = max(1.0, n / reference_n) ** exponent * max(1.0, d_star / reference_d)
    return int(min(cap, math.ceil(base * scale)))


def depth_schedule(n, d_star, *, probe=12, growth=4, **kwargs):
    """Per-stage trial counts: ``probe``, then ``growth`` times more per
    stage, summing to `screening_trials` (``probe`` alone when that is
    smaller)."""
    total = max(probe, screening_trials(n, d_star, **kwargs))
    stages, spent, step = [], 0, probe
    while spent < total:
        step = min(step, total - spent)
        stages.append(step)
        spent += step
        step *= growth
    return stages


PRUNE_BACKEND_TRIAL_FRACTION = 0.5
"""Fraction of the pure schedule's total trials an injected both-sectors
prune backend runs. Measured 2026-12-14 on 72 sampled neighbours
against a 100,000-trial both-sectors reference (68 reference drops):
detection 92.6% at fraction 1.0, 88.2% at 0.5, 85.3% at 0.25, 76.5%
at 0.1, with zero false drops at every fraction (drops require a
validated witness). 0.5 halves kernel time for ~4 points of
detection; false keeps cost downstream stages, false drops are
impossible by validation."""


def reach_prune(state, d_star, *, sectors=("X", "Z"), seed=0, schedule=None,
                backend=None, **schedule_kwargs):
    """Probe, then deepen; drop as soon as a witness is lighter than ``d*``.

    Returns a dict: ``drop`` (a validated witness of weight below ``d*``
    exists, so the candidate cannot strictly improve the board), ``d_upper``
    (the lightest witness weight found, an upper bound), ``witnesses``
    (``{side: support}``, each validated by `information_set_witness`),
    ``trials`` (per sector, summed over stages) and ``stages``.

    Sound: a candidate is dropped only on a witness, and its true distance
    is at most that witness's weight, so no candidate whose distance is at
    least ``d*`` is ever dropped. A kept candidate has only an upper bound
    ``d_upper >= d*``; it is a prediction, never a lower bound.

    ``backend`` injects a witness-search backend (see
    `information_set_witness`); the drop rule is unchanged because every
    returned witness is still validated before it can drop anything.
    A backend with ``prune_both`` takes the both-sectors shortcut only
    when ``sectors`` is both X and Z; a single-sector call uses the
    per-sector path above.
    """
    if schedule is None:
        schedule = depth_schedule(state.n(), d_star, **schedule_kwargs)
    if backend is not None and hasattr(backend, "prune_both") \
            and set(sectors) == {"X", "Z"}:
        # One both-sectors call at the schedule's total depth (with a
        # backend trial fraction, measured on the DEM kernel: drop
        # detection at a fraction of the pure schedule matches the
        # full schedule's). Drop semantics are unchanged: only a
        # validated witness below d* drops.
        total = max(1, int(sum(schedule) * PRUNE_BACKEND_TRIAL_FRACTION))
        raw, _run = backend.prune_both(state, d_star, trials=total, seed=seed)
        best = {}
        for side, support in (raw or {}).items():
            try:
                labels = tuple(sorted(int(q) for q in support))
                validate_witness(state, side, labels, len(labels))
            except (Malformed, NoDerivation, TypeError, ValueError):
                continue
            if labels:
                best[side] = labels
        d_upper = min((len(s) for s in best.values()), default=None)
        return {"drop": d_upper is not None and d_upper < d_star,
                "d_upper": d_upper, "witnesses": best,
                "trials": total, "stages": 1}
    if backend is not None:
        # One call per sector at the schedule's total depth: the staged
        # deepening exists to stop pure trials early, while an injected
        # backend has no per-stage early stop to exploit, and each call
        # re-derives its kernel basis. Drop semantics are unchanged (a
        # validated witness below d*), and the kept witnesses are the
        # lightest found at the total depth.
        total = sum(schedule)
        best = {}
        for side in sectors:
            support, _ = information_set_witness(
                state, side, trials=total, seed=seed, stop_at=d_star - 1,
                backend=backend)
            if support is not None and (
                    side not in best or len(support) < len(best[side])):
                best[side] = support
        d_upper = min((len(s) for s in best.values()), default=None)
        return {"drop": d_upper is not None and d_upper < d_star,
                "d_upper": d_upper, "witnesses": best,
                "trials": total, "stages": 1}
    best = {}
    trials = 0
    for stage, count in enumerate(schedule):
        for side in sectors:
            support, _ = information_set_witness(
                state, side, trials=count, seed=seed + 7919 * stage,
                stop_at=d_star - 1, backend=backend)
            if support is not None and (side not in best or len(support) < len(best[side])):
                best[side] = support
        trials += count
        d_upper = min((len(s) for s in best.values()), default=None)
        if d_upper is not None and d_upper < d_star:
            return {"drop": True, "d_upper": d_upper, "witnesses": best,
                    "trials": trials, "stages": stage + 1}
    d_upper = min((len(s) for s in best.values()), default=None)
    return {"drop": False, "d_upper": d_upper, "witnesses": best, "trials": trials,
            "stages": len(schedule)}


def ledger_with_witnesses(state, witnesses):
    """``DistanceLedger.for_constructed`` lowered by the witnesses, through
    the consumer's transport (each is re-validated there)."""
    ledger = DistanceLedger.for_constructed(state)
    if witnesses:
        ledger = ledger.propagate({"op": "C-SKIP"}, state,
                                  observations={s: tuple(v) for s, v in witnesses.items()})
    return ledger


# -- the source ----------------------------------------------------------------


MODES = ("frontier", "same-d")


DEFAULT_CHUNK = 32
"""Neighbours of one parent built per visit. Each kept neighbour costs one
`reach_prune`, and the round robin moves to the next parent only once a
chunk is used up, so the chunk bounds how long one parent holds a round. On
the qldpc-challenge board at ``n = 252`` with thresholds ``d* = 26`` to
``31``, a prune took about 5 to 8 s; with a chunk of 256 the first candidate
was handed out after 23 minutes, while a chunk of 32 (the v0.3.3
neighbourhood campaign's setting) handed out candidates continuously.
Raise it for small codes, where a prune costs milliseconds."""


# Presentation-family priority for parent_order="yield" (lower visits
# earlier): measured one-term yield concentrates in bivariate-bicycle and
# smallgroup presentations and is ~zero for cyclic ones.
_PRESENTATION_YIELD_PRIORITY = {
    "bivariate-bicycle": 0,
    "smallgroup": 1,
    "abelian": 2,
    "dicyclic": 3,
    "dihedral": 3,
    "metacyclic": 3,
    "affine": 3,
    "cyclic": 4,
}


def _yield_order_key(parent):
    point = parent.get("point") or ()
    n = point[0] if len(point) > 0 else 0
    k = point[1] if len(point) > 1 else 0
    return (_PRESENTATION_YIELD_PRIORITY.get(parent.get("family"), 3), -k, n)


class NeighbourhoodSource:
    """One-move neighbours of rebuilt board parents (`load_parents`).

    Parents are visited round robin; each visit builds the next ``chunk``
    (`DEFAULT_CHUNK`) neighbours of one parent (``moves``,
    ``two_term_samples``), drops those with ``k = 0`` or a disconnected
    Tanner graph (the board refuses them), ranks the rest (``mode``), and,
    with ``prune``, runs `reach_prune` on each before handing it out.
    ``stats`` counts enumerated, ``k = 0``, disconnected, off-target,
    screened, pruned and kept neighbours, per parent family, and samples
    where the off-target ones landed (``off_target_points``,
    `search_targets.note_off_target`). The beam is not read: the parents
    are the board's.

    **Time cap.** `propose` takes a ``deadline`` (a `time.monotonic` value,
    from `FrontierSearch.step`): past it, it returns what it has, sets
    ``timed_out``, and carries on from the same place on the next call. The
    deadline is read between neighbours, so one call overruns by at most one
    `reach_prune`.

    **Checkpoint.** `checkpoint_state` records how many neighbours of each
    parent were enumerated and the ranked neighbours not yet handed out (as
    supports, rebuilt on `restore_state`). Enumeration order is fixed, so a
    restored source continues where it stopped. With
    ``parent_order="yield"`` the base-parent order is recorded too, and
    `restore_state` refuses a differently ordered source (positions are
    per-parent indices); the witness backend name is recorded and
    likewise guarded, since a different backend is a different stream. With ``two_term_samples``
    the sampled neighbours are drawn again on a resume and may differ from
    those of an uninterrupted run; the search then counts any repeat as a
    duplicate.

    **Adopting finds.** With ``adopt_finds`` a neighbour this source handed
    out that the search keeps as promising (a beam entry with its label)
    becomes a parent too, so its own neighbours, two moves from the board
    entry, are enumerated next; ``max_adopted`` caps how many. An adopted
    parent's ``point`` is the find's, whose ``d`` is an upper bound, and its
    neighbours name the find's beam label as their ``parent``.

    In ``same-d`` mode a neighbour is compared with its parent's ``d``; for
    an adopted parent that is the find's witness upper bound, which can sit
    above the true distance. "Same ``d``" can then mean better than the
    true parent's, and the gap compounds with each adopted generation.

    The source remembers each neighbour it handed out (``_made``, also in
    the checkpoint) only while adoption could still read it: an entry whose
    label is not in the beam the source is fed (it never entered, or it
    has left) is dropped at the next call, as is everything once
    ``max_adopted`` is reached. ``_made`` therefore holds at most the fed
    beam plus one call's neighbours. A find the allocation leaves out of
    the beam it feeds this source counts as having left.
    """

    name = "neighbourhood"
    takes_deadline = True

    def __init__(self, parents, board_entries, *, mode="frontier", moves=None,
                 two_term_samples=0, prune=True, chunk=DEFAULT_CHUNK, prune_kwargs=None,
                 name=None, adopt_finds=False, max_adopted=None, parent_order=None,
                 witness_backend=None, skip_pairs=None):
        if mode not in MODES:
            raise Malformed("neighbourhood mode must be one of %s" % (MODES,))
        if parent_order not in (None, "yield"):
            raise Malformed("neighbourhood parent_order must be None or 'yield', got %r"
                            % (parent_order,))
        self.parent_order = parent_order
        self.parents = list(parents)
        if parent_order == "yield":
            # Expected-yield visit order (search control only): measured
            # campaigns find neighbours overwhelmingly from
            # bivariate-bicycle/smallgroup presentations with high parent
            # k, and ~nothing from cyclic ones, so round-robin in load
            # order reaches the productive parents late. Sort by
            # presentation family priority, then descending parent k,
            # then ascending n. Checkpoint restore guards the order.
            self.parents.sort(key=_yield_order_key)
        self.base_parents = len(self.parents)
        self.adopt_finds = adopt_finds
        self.max_adopted = max_adopted
        self._made = {}       # beam label of a kept neighbour -> (parent index, a, b)
        self._adopted = []    # (label, parent index, a, b, point) in adoption order
        self._adopted_last = 0
        self.board = list(board_entries)
        self.mode = mode
        self.moves = tuple(moves or (("replace", "drop") if mode == "same-d"
                                     else ("replace",)))
        self.two_term_samples = two_term_samples
        self.prune = prune
        self.chunk = chunk
        self.prune_kwargs = dict(prune_kwargs or {})
        # Injected witness backend for the prune (see `reach_prune`); a
        # ``backend`` already in prune_kwargs wins.
        self.witness_backend = witness_backend
        # (parent_ref, move_json) pairs a previous segment already
        # evaluated: skipped in `_fill` before any build or prune, so a
        # rerun does not repay their screening cost (counted as
        # ``skipped_known`` per family). Matching is by the move's JSON
        # form, so pairs recorded under a different move representation
        # (e.g. before the support interleaving) may miss and
        # simply be screened again — harmless. Adopted parents have no
        # slug and are never skipped.
        self.skip_pairs = set(skip_pairs or ())
        if name:
            self.name = name
        self._iters = {}
        self._consumed = {}     # parent index -> neighbours enumerated so far
        self._done = set()
        self._pending = []
        self._turn = 0
        self.timed_out = False
        self.stats = {}
        self.targets = None

    def set_targets(self, targets):
        """Aim at ``targets`` (`machine.search_targets.TargetSet`). The moves
        keep ``n``, so a parent whose ``n`` no target admits is skipped; a
        neighbour whose ``(n, k, w)`` is in no target is off target; and the
        prune's threshold is the target's (the board's, or the target's own
        ``d`` floor when that is higher).

        A target box that no parent's own ``(n, k, w)`` satisfies warns
        loudly: a box whose weight cap sits below the parents' check weight
        makes every non-``k = 0`` neighbour off target by construction, and
        the run then reads as a clean negative that was a misaimed box (the
        calculus-smellcheck-2026-12-09 lane B probe spent its budget this
        way). The warning is search control only: the search still runs, and
        a box aimed at an ``n`` band away from the parents' own is legitimate.
        """
        self.targets = targets
        for index, parent in enumerate(self.parents):
            if not targets.holds_n(parent["point"][0]):
                self._done.add(index)
                stats = self._family_stats(parent["family"])
                stats["parent_off_target"] = stats.get("parent_off_target", 0) + 1
        self._warn_unsatisfiable_boxes(targets)

    def _warn_unsatisfiable_boxes(self, targets):
        """Warn when a target's weight cap excludes every parent's weight.

        Only boxes whose ``n`` band admits at least one parent are checked:
        a box aimed at an ``n`` band away from the parents' own is a
        legitimate aim (the search reaches it by adoption or other
        sources), but a box the parents' ``n`` band admits while their
        check weight sits above its cap is a misaim that reads as a clean
        negative.
        """
        for target in targets:
            lo, hi = target.n
            in_band = [parent for parent in self.parents
                       if lo <= parent["point"][0]
                       and (hi is None or parent["point"][0] <= hi)]
            if not in_band:
                continue
            satisfiable = any(
                target.contains(parent["point"][0], parent["point"][1],
                                parent["point"][3])
                for parent in in_band)
            if satisfiable:
                continue
            weights = sorted({parent["point"][3] for parent in in_band})
            warnings.warn(
                "target %r is satisfied by no parent's own (n, k, w): the "
                "parents in its n band carry check weights %s, above the "
                "box's weight cap, so every non-k=0 neighbour is off "
                "target by construction. Match the box to the parents' "
                "weight class, or aim it from other parents." % (target.name, weights),
                stacklevel=3,
            )

    def _family_stats(self, family):
        return self.stats.setdefault(family, {
            "enumerated": 0, "k_zero": 0, "disconnected": 0, "off_target": 0, "screened": 0,
            "pruned": 0, "kept": 0, "refused": 0, "skipped_known": 0, "timings": {}})

    def _iterator(self, index, rng):
        if index not in self._iters:
            parent = self.parents[index]
            it = neighbours(parent["presentation"], moves=self.moves,
                            two_term_samples=self.two_term_samples, rng=rng)
            # After `restore_state`: skip what was enumerated before.
            skip = self._consumed.get(index, 0)
            if skip:
                next(itertools.islice(it, skip - 1, skip), None)
            self._iters[index] = it
        return self._iters[index]

    def _target(self, parent, n, k, w, d_star):
        """Rank key, or ``None`` when the mode skips the neighbour."""
        _, pk, pd, pw = parent["point"]
        if self.mode == "same-d":
            if d_star > pd:
                return None
            if k > pk and w <= pw:
                return (0, -k, w, d_star)
            if k == pk and w < pw:
                return (1, w, -k, d_star)
            return None
        return (max(0, d_star - pd), -k, w)

    def _fill(self, rng, deadline=None):
        """Build the next chunk of one parent's neighbours (less than a
        chunk when ``deadline`` passes first)."""
        live = [i for i in range(len(self.parents)) if i not in self._done]
        if not live:
            return False
        index = live[self._turn % len(live)]
        self._turn += 1
        parent = self.parents[index]
        stats = self._family_stats(parent["family"])
        it = self._iterator(index, rng)
        batch = []
        for _ in range(self.chunk):
            if deadline is not None and time.monotonic() >= deadline:
                break
            item = next(it, None)
            if item is None:
                self._done.add(index)
                break
            pres, move = item
            self._consumed[index] = self._consumed.get(index, 0) + 1
            stats["enumerated"] += 1
            if self.skip_pairs and parent.get("slug") is not None and (
                    ("codes/%s.json" % parent["slug"],
                     json.dumps(move, default=str)) in self.skip_pairs):
                stats["skipped_known"] = stats.get("skipped_known", 0) + 1
                continue
            if self.mode == "same-d" and len(parent["point"]) > 3:
                # Exact pre-build weight: every row of the two-block checks
                # has |a| + |b| ones, and both same-d classes in `_target`
                # require w <= the parent's w, so a heavier presentation
                # cannot rank. Skipping the build keeps the off-target
                # count (without the off-target point sample, which needs
                # the built state's k).
                if len(pres["a"]) + len(pres["b"]) > parent["point"][3]:
                    stats["off_target"] += 1
                    continue
            _t0 = time.monotonic()
            try:
                state = build_presentation(pres)
            except (Malformed, NoDerivation):
                stats["refused"] += 1
                continue
            finally:
                _timings = stats.setdefault("timings", {})
                _timings["build_seconds"] = _timings.get("build_seconds", 0.0) + (
                    time.monotonic() - _t0)
            _t0 = time.monotonic()
            k = state.k()
            _timings = stats.setdefault("timings", {})
            _timings["k_seconds"] = _timings.get("k_seconds", 0.0) + (
                time.monotonic() - _t0)
            if k < 1:
                stats["k_zero"] += 1
                continue
            _t0 = time.monotonic()
            connected = board_connected(state)
            _timings = stats.setdefault("timings", {})
            _timings["connected_seconds"] = _timings.get("connected_seconds", 0.0) + (
                time.monotonic() - _t0)
            if not connected:
                stats["disconnected"] += 1
                continue
            n, w = state.n(), state.w()
            if self.targets is not None:
                d_star = self.targets.threshold(n, k, w, self.board)
                if d_star is None:
                    stats["off_target"] += 1
                    note_off_target(stats.setdefault("off_target_points", {}), n, k, w)
                    continue
            else:
                d_star = reach_threshold(n, k, w, self.board)
            rank = self._target(parent, n, k, w, d_star)
            if rank is None:
                stats["off_target"] += 1
                note_off_target(stats.setdefault("off_target_points", {}), n, k, w)
                continue
            batch.append((rank, rng.random(), index, pres, move, state, d_star))
        batch.sort(key=lambda item: (item[0], item[1]))
        self._pending.extend(batch)
        self._pending.sort(key=lambda item: (item[0], item[1]))
        return True

    def _adopted_parent(self, label, base, a, b, point):
        parent = self.parents[base]
        pres = dict(parent["presentation"], a=tuple(a), b=tuple(b))
        return dict(parent, slug=None, label=label, point=tuple(point), presentation=pres,
                    state=build_presentation(pres), rebuilt_from="search find",
                    checks_match=True,
                    adopted_from=parent.get("label") or parent.get("slug"))

    def _adopt(self, beam):
        """Make the beam's promising finds from this source parents."""
        self._adopted_last = 0
        if beam is None:
            return
        in_beam = {entry.get("label") for entry in beam}
        self._made = {label: made for label, made in self._made.items()
                      if label in in_beam}
        for entry in beam:
            label = entry.get("label")
            if not entry.get("promising") or label not in self._made:
                continue
            if self._adoption_full():
                break
            base, a, b = self._made.pop(label)
            point = tuple(entry["point"])
            self.parents.append(self._adopted_parent(label, base, a, b, point))
            self._adopted.append((label, base, a, b, point))
            self._adopted_last += 1
            stats = self._family_stats(self.parents[base]["family"])
            stats["adopted"] = stats.get("adopted", 0) + 1
        if self._adoption_full():
            self._made = {}

    def _adoption_full(self):
        return self.max_adopted is not None and len(self._adopted) >= self.max_adopted

    def propose(self, budget, *, beam=None, rng, deadline=None):
        out = []
        self.timed_out = False
        if self.adopt_finds:
            self._adopt(beam)
        while len(out) < budget:
            if deadline is not None and time.monotonic() >= deadline:
                self.timed_out = True
                break
            if not self._pending and not self._fill(rng, deadline):
                break
            if not self._pending:
                continue
            _, _, index, pres, move, state, d_star = self._pending.pop(0)
            parent = self.parents[index]
            stats = self._family_stats(parent["family"])
            reach = None
            witnesses = {}
            if self.prune:
                stats["screened"] += 1
                prune_kwargs = dict(self.prune_kwargs)
                if self.witness_backend is not None:
                    prune_kwargs.setdefault("backend", self.witness_backend)
                _t0 = time.monotonic()
                reach = reach_prune(state, d_star, seed=rng.randrange(1 << 30),
                                    **prune_kwargs)
                _timings = stats.setdefault("timings", {})
                _timings["prune_seconds"] = _timings.get("prune_seconds", 0.0) + (
                    time.monotonic() - _t0)
                if reach["drop"]:
                    stats["pruned"] += 1
                    continue
                witnesses = reach["witnesses"]
            stats["kept"] += 1
            try:
                ledger = ledger_with_witnesses(state, witnesses)
            except (Malformed, NoDerivation):
                ledger = DistanceLedger.for_constructed(state)
            if self.adopt_finds and not self._adoption_full():
                from machine.frontier_search import state_fingerprint
                self._made[state_fingerprint(state)[:12]] = (index, tuple(pres["a"]),
                                                             tuple(pres["b"]))
            slug = parent.get("slug")
            out.append({
                "source": self.name, "state": state, "ledger": ledger,
                "n": state.n(), "k": state.k(),
                "provenance": {
                    "operation": "L-GROUP-ALGEBRA",
                    "move": move,
                    "parent": "codes/%s.json" % slug if slug else parent.get("label"),
                    "parent_point": list(parent["point"]),
                    "parent_family": parent["family"],
                    "parent_rebuilt_from": parent["rebuilt_from"],
                    "parent_checks_match": parent["checks_match"],
                    "parent_presentation": presentation_json(parent["presentation"]),
                    "presentation": presentation_json(pres),
                    "reach": None if reach is None else {
                        "d_star": d_star, "d_upper": reach["d_upper"],
                        "trials_per_sector": reach["trials"],
                        "note": "d_upper is a witness upper bound; a kept "
                                "candidate is a prediction"},
                    "mode": self.mode,
                },
            })
        return out

    def exhausted(self):
        # With adoption, a call that adopted a find has new parents to visit.
        return (not self._pending and len(self._done) == len(self.parents)
                and not self._adopted_last)

    def checkpoint_state(self):
        """The source's position, for `machine.search_checkpoint`."""
        return {
            "parents": self.base_parents,
            "parent_slugs": [p.get("slug") for p in self.parents[:self.base_parents]],
            "parent_identities": [_parent_identity(p)
                                  for p in self.parents[:self.base_parents]],
            "witness_backend": (witness_backend_name(self.witness_backend)
                                if self.witness_backend is not None else None),
            "adopted": list(self._adopted),
            "made": dict(self._made),
            "consumed": dict(self._consumed),
            "done": set(self._done),
            "turn": self._turn,
            "stats": {family: dict(stats) for family, stats in self.stats.items()},
            "pending": [(rank, tie, index, tuple(pres["a"]), tuple(pres["b"]), move, d_star)
                        for rank, tie, index, pres, move, _, d_star in self._pending],
        }

    def _guard_backend(self, state):
        saved_backend = state.get("witness_backend")
        current_backend = (witness_backend_name(self.witness_backend)
                           if self.witness_backend is not None else None)
        if saved_backend != current_backend:
            raise Malformed(
                "the checkpoint was written with witness backend %r, this source has %r; "
                "rebuild the source with the same witness_backend"
                % (saved_backend, current_backend))

    def rebind_state(self, state):
        """Restore under a moved board: map positions by parent identity.

        Base parents are matched by ``[slug, digest]`` identity (the
        checkpoint's recorded ``parent_identities`` against this
        source's parents, in whatever order they were built): an entry
        revised in place — same slug, different presentation — does
        not inherit the old position, it starts fresh. Positions for
        absent parents are dropped. Adopted parents follow their base
        parent. A checkpoint written before identities were recorded
        rebinds by slug alone, and before slugs by index only when the
        parent count is unchanged. The witness backend guard is the
        same as `restore_state`'s.
        """
        self._guard_backend(state)
        old_count = state["parents"]
        old_ids = state.get("parent_identities")
        old_slugs = state.get("parent_slugs")
        new_base = list(self.parents[:self.base_parents])
        id_to_new = {}
        for i, parent in enumerate(new_base):
            if old_ids is not None:
                key = tuple(_parent_identity(parent))
            elif parent.get("slug") is not None:
                key = parent["slug"]
            else:
                continue
            id_to_new.setdefault(key, i)

        def map_index(index, adopted_map):
            if index < old_count:
                if old_ids is not None:
                    if index >= len(old_ids):
                        return None
                    return id_to_new.get(tuple(old_ids[index]))
                if old_slugs is None:
                    return index if index < self.base_parents else None
                slug = old_slugs[index] if index < len(old_slugs) else None
                return id_to_new.get(slug)
            return adopted_map.get(index - old_count)

        adopted_map = {}
        kept_adopted = []
        self.parents = list(new_base)
        for ordinal, (label, base, a, b, point) in enumerate(state.get("adopted", ())):
            new_base_index = map_index(base, adopted_map)
            if new_base_index is None:
                continue
            adopted_map[ordinal] = len(self.parents)
            kept_adopted.append((label, new_base_index, a, b, point))
            self.parents.append(self._adopted_parent(label, new_base_index, a, b, point))
        self._adopted = kept_adopted
        self._made = {}
        for label, (index, a, b) in state.get("made", {}).items():
            mapped = map_index(index, adopted_map)
            if mapped is not None:
                self._made[label] = (mapped, a, b)
        self._iters = {}
        self._consumed = {}
        for index, count in state["consumed"].items():
            mapped = map_index(index, adopted_map)
            if mapped is not None:
                self._consumed[mapped] = count
        self._done = {mapped for mapped in
                      (map_index(i, adopted_map) for i in state["done"])
                      if mapped is not None}
        self._turn = state["turn"]
        self.stats = {family: dict(stats) for family, stats in state["stats"].items()}
        self._pending = []
        for rank, tie, index, a, b, move, d_star in state["pending"]:
            mapped = map_index(index, adopted_map)
            if mapped is None:
                continue
            pres = dict(self.parents[mapped]["presentation"], a=a, b=b)
            try:
                built = build_presentation(pres)
            except (Malformed, NoDerivation):
                continue
            self._pending.append((rank, tie, mapped, pres, move, built, d_star))

    def restore_state(self, state):
        if state["parents"] != self.base_parents:
            raise Malformed("the checkpoint was written for %d parents, this source has %d"
                            % (state["parents"], self.base_parents))
        saved_ids = state.get("parent_identities")
        if saved_ids is not None:
            current_ids = [_parent_identity(p) for p in self.parents[:self.base_parents]]
            if [list(x) for x in saved_ids] != current_ids:
                raise Malformed(
                    "the checkpoint was written for a different parent set or order; "
                    "rebuild the source with the same parents (slug and presentation)")
        else:
            saved_order = state.get("parent_slugs")
            if saved_order is not None:
                current = [p.get("slug") for p in self.parents[:self.base_parents]]
                if list(saved_order) != current:
                    raise Malformed(
                        "the checkpoint was written for a different parent order; "
                        "rebuild the source with the same parent_order")
        self._guard_backend(state)
        del self.parents[self.base_parents:]
        self._adopted = list(state.get("adopted", ()))
        for label, base, a, b, point in self._adopted:
            self.parents.append(self._adopted_parent(label, base, a, b, point))
        self._made = dict(state.get("made", {}))
        self._iters = {}
        self._consumed = dict(state["consumed"])
        self._done = set(state["done"])
        self._turn = state["turn"]
        self.stats = {family: dict(stats) for family, stats in state["stats"].items()}
        self._pending = []
        for rank, tie, index, a, b, move, d_star in state["pending"]:
            pres = dict(self.parents[index]["presentation"], a=a, b=b)
            self._pending.append((rank, tie, index, pres, move,
                                  build_presentation(pres), d_star))

    def report(self):
        out = {"mode": self.mode, "moves": list(self.moves), "parents": len(self.parents),
               "parent_order": self.parent_order,
               "adopted": len(self._adopted), "per_family": self.stats}
        if self.witness_backend is not None:
            out["witness_backend"] = witness_backend_name(self.witness_backend)
        return out


NEIGHBOURHOOD = ("neighbourhood", "neighbourhood-same-d")
"""Source names `machine/experiments/frontier_search_run.py` accepts."""


def neighbourhood_source(name, board, board_entries, *, frontier_only=True,
                         presentation_families=None, **kwargs):
    """The source ``name`` (one of `NEIGHBOURHOOD`) on the board's frontier
    two-block parents; ``kwargs`` go to `NeighbourhoodSource`.
    ``presentation_families`` filters the rebuilt parents by presentation
    family (see `load_parents`)."""
    if name not in NEIGHBOURHOOD:
        raise Malformed("unknown neighbourhood source %r" % (name,))
    parents, report = load_parents(board, frontier_only=frontier_only,
                                   presentation_families=presentation_families)
    mode = "same-d" if name.endswith("same-d") else "frontier"
    source = NeighbourhoodSource(parents, board_entries, mode=mode, name=name, **kwargs)
    source.rebuild_report = report
    return source
