"""Finite checks for the deletion descent of the balanced family.

`spec/OPERATIONAL_SEMANTICS.md` §4.80 reduces transition completeness of
F_{L-BALANCED} for the elementary fragment to a deletion property: a member
*descends* when some path of `C-DELETE-CHECK` steps from it passes only
through members and ends at a member whose Z row space has dimension at most
1 (the class F_{<= 1} of §4.75, Corollary 5). Lemma 5 there shows that the
descending members are joined to one another inside the family, so the family
is transition complete if every member descends.

This script checks the deletion property on three and four qubits. For every
CSS code on n qubits that Proposition 12 of §4.75 does not exclude and whose Z
row space has dimension at least 2, and for every basis of that Z row space
(every display of the sector), it looks for an order of deleting displayed
Z-rows that passes only through codes with a recorded balanced input and
stops at dimension 1. The recorded inputs are those of
`family_transition_checks.SMALL_BALANCED_INSTANCES` (two and three qubits)
and `balanced_four_qubit_instances.json` (four qubits). Every input is
evaluated with the consumer's own constructor: a recorded input that
evaluates to a code is a membership certificate for that code, whatever
search found it. The search that found the four-qubit inputs is not
committed and is not needed to reproduce anything below.

The census of four-qubit codes: the recorded inputs reach every code on four
qubits that Proposition 12 does not exclude, except the full X code, whose
membership is not decided.

    python3 machine/experiments/balanced_descent_checks.py
"""

import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for path in (ROOT, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

from machine import constructors  # noqa: E402

import family_transition_checks as ftc  # noqa: E402
import hgp_transition_search as hgp_search  # noqa: E402

FOUR_QUBIT_INSTANCES = os.path.join(HERE, "balanced_four_qubit_instances.json")


def four_qubit_instances():
    with open(FOUR_QUBIT_INSTANCES) as handle:
        return json.load(handle)


def evaluate(generators, h1, action1, h2, action2):
    return constructors.balanced_product(
        {"generators": generators}, h1, action1, h2, action2)[0]


def recorded_member_keys():
    """The code keys of every recorded input: the two- and three-qubit inputs
    of §4.75 and the four-qubit inputs of §4.80."""
    keys = set()
    for gens, h1, a1, h2, a2 in ftc.SMALL_BALANCED_INSTANCES:
        keys.add(ftc.code_key(evaluate(gens, h1, a1, h2, a2)))
    for entry in four_qubit_instances():
        keys.add(ftc.code_key(evaluate(entry["generators"], entry["H1"],
                                       entry["action1"], entry["H2"],
                                       entry["action2"])))
    return keys


def span(masks):
    vectors = {0}
    for m in masks:
        if m not in vectors:
            vectors |= {v ^ m for v in vectors}
    return frozenset(vectors)


def bases(space):
    """Every basis of ``space`` (a set of masks containing 0), as a tuple."""
    dim = ftc.dimension(space)
    vectors = sorted(v for v in space if v)
    for basis in itertools.combinations(vectors, dim):
        if len(span(basis)) == 1 << dim:
            yield basis


def key(n, x_space, z_space):
    return hgp_search.code_key(tuple(range(n)),
                               frozenset(v for v in x_space if v),
                               frozenset(v for v in z_space if v))


def descends(n, x_space, basis, members):
    """Some order of deleting the Z-rows ``basis`` one at a time passes only
    through codes in ``members`` and stops at a single Z-row."""
    if len(basis) <= 1:
        return True
    for k in range(len(basis)):
        rest = basis[:k] + basis[k + 1:]
        if (key(n, x_space, span(rest)) in members
                and descends(n, x_space, rest, members)):
            return True
    return False


def deletion_descent(n, members):
    """(codes checked, failures) over the codes on ``n`` qubits that
    Proposition 12 does not exclude and whose Z row space has dimension at
    least 2. A failure is (X row space, a basis of the Z row space with no
    descending deletion order)."""
    checked = 0
    failures = []
    for x_space, z_space in ftc.all_css_codes(n).values():
        if ftc.excluded_without_x_rows(n, x_space, z_space):
            continue
        if ftc.dimension(z_space) <= 1:
            continue
        checked += 1
        for basis in bases(z_space):
            if not descends(n, x_space, basis, members):
                failures.append((sorted(v for v in x_space if v), basis))
                break
    return checked, failures


def four_qubit_census(members):
    """The CSS codes on four qubits split into those with a recorded input,
    those Proposition 12 excludes, the full X code, and the rest, which are
    listed as (X row space, Z row space)."""
    codes = ftc.all_css_codes(4)
    reached = {k for k in codes if k in members}
    excluded = {k for k, (x, z) in codes.items()
                if ftc.excluded_without_x_rows(4, x, z)}
    full_x = {k for k, (x, z) in codes.items() if len(x) == 16}
    left = set(codes) - reached - excluded - full_x
    return {
        "codes": len(codes), "reached": len(reached),
        "excluded_by_proposition_12": len(excluded),
        "full_x_reached": bool(full_x & reached),
        "reached_and_excluded": len(reached & excluded),
        "not_reached": sorted(
            (sorted(v for v in codes[k][0] if v),
             sorted(v for v in codes[k][1] if v)) for k in left),
    }


def run(out=sys.stdout):
    members = recorded_member_keys()
    report = {"recorded_four_qubit_inputs": len(four_qubit_instances())}
    for n in (3, 4):
        checked, failures = deletion_descent(n, members)
        report["descent_on_%d_qubits" % n] = {
            "codes_with_dim_z_at_least_2": checked,
            "displays_without_descent": len(failures)}
    report["four_qubit_census"] = four_qubit_census(members)
    report["status"] = ("finite check in the consumer, replaying the kernel "
                        "check of lean/CodeCalculus/BalancedDescent.lean: "
                        "membership comes from recorded inputs, exclusion "
                        "from §4.75, Proposition 12; the full X code is not "
                        "decided")
    json.dump(report, out, indent=2)
    out.write("\n")
    return report


if __name__ == "__main__":
    run()
