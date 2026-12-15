"""Finite checks for the balanced family on five qubits, and for the
twin-pair construction of `spec/OPERATIONAL_SEMANTICS.md` §4.97.

Membership. `balanced_five_qubit_instances.json` records `L-BALANCED`
inputs, each with its group given by a multiplication table and its actions
given per group element. Every input is evaluated with the consumer's own
constructor: a recorded input that evaluates to a code is a membership
certificate for that code, whatever search found it. The search that found
the inputs is not committed and is not needed to reproduce anything below.
`five_qubit_census` splits the 273 CSS codes on five qubits up to a bijection
into those with a recorded input, those that §4.75, Proposition 12, or
§4.89, Proposition 15, excludes, and the rest, which are listed.

Descent. For every code on five qubits with a recorded input and a Z row
space of dimension at least 2, and for every basis of that row space,
`deletion_descent` (of `balanced_descent_checks`) looks for an order of
deleting Z-rows through codes with a recorded input.

Twin pairs. `twin_pair_construction_checks` evaluates the input of §4.97,
Proposition 16, for random parameters and compares the value with the code
the proposition names, up to a bijection of the qubits. This is evidence for the hand
computation, not part of it.

    python3 machine/experiments/balanced_five_qubit_checks.py
"""

import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for path in (ROOT, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

from machine import constructors  # noqa: E402

import balanced_descent_checks as bdc  # noqa: E402
import family_transition_checks as ftc  # noqa: E402

FIVE_QUBIT_INSTANCES = os.path.join(HERE, "balanced_five_qubit_instances.json")


def five_qubit_instances():
    with open(FIVE_QUBIT_INSTANCES) as handle:
        return json.load(handle)


def evaluate(entry):
    return constructors.balanced_product(
        {"table": entry["table"]}, entry["H1"], entry["action1"],
        entry["H2"], entry["action2"])[0]


def five_qubit_member_keys():
    return {ftc.code_key(evaluate(entry)) for entry in five_qubit_instances()}


def allowed(n, x_space, z_space):
    """Not excluded by §4.75, Proposition 12, or §4.89, Proposition 15."""
    if ftc.excluded_without_x_rows(n, x_space, z_space):
        return False
    return len(x_space) < (1 << n)


def five_qubit_census(members):
    codes = ftc.all_css_codes(5)
    allowed_keys = {k for k, (x, z) in codes.items() if allowed(5, x, z)}
    reached = {k for k in codes if k in members}
    left = allowed_keys - reached
    return {
        "codes": len(codes),
        "allowed": len(allowed_keys),
        "reached": len(reached),
        "reached_and_not_allowed": len(reached - allowed_keys),
        "not_reached": sorted(
            (sorted(v for v in codes[k][0] if v),
             sorted(v for v in codes[k][1] if v)) for k in left),
    }


def twin_pair_input(sigma, h):
    """The input of §4.97, Proposition 16: G = Z_2, H1 with the rows h_k and
    sigma(h_k), the generator exchanging them and acting on the columns by
    sigma; H2 = [1 1] with the generator exchanging its columns."""
    n_i = len(sigma)
    h1 = []
    rows = []
    for k, hk in enumerate(h):
        h1.append(list(hk))
        h1.append([hk[sigma[i]] for i in range(n_i)])
        rows += [2 * k + 1, 2 * k]
    action1 = {"rows": [rows], "cols": [list(sigma)]}
    action2 = {"rows": [[0]], "cols": [[1, 0]]}
    return h1, action1, [[1, 1]], action2


def twin_pair_code(sigma, h):
    """The code Proposition 16 names, on the qubits I (0..|I|-1) then
    k-bar (|I| + k): X spanned by (h_k, e_k) and (sigma h_k, e_k), Z by
    (e_i + e_sigma(i), ((h_k + sigma h_k)(i))_k) over the 2-cycles."""
    n_i = len(sigma)
    x_rows, z_rows = [], []
    for k, hk in enumerate(h):
        bit = 1 << (n_i + k)
        x_rows.append(sum(1 << i for i in range(n_i) if hk[i]) | bit)
        x_rows.append(sum(1 << i for i in range(n_i) if hk[sigma[i]]) | bit)
    for i in range(n_i):
        if sigma[i] > i:
            v = (1 << i) | (1 << sigma[i])
            for k, hk in enumerate(h):
                if hk[i] != hk[sigma[i]]:
                    v |= 1 << (n_i + k)
            z_rows.append(v)
    return bdc.span(x_rows), bdc.span(z_rows)


def twin_pair_construction_checks(trials=400, seed=97):
    rng = random.Random(seed)
    mismatches = []
    for _ in range(trials):
        n_i = rng.randint(1, 5)
        r = rng.randint(1, 3)
        points = list(range(n_i))
        rng.shuffle(points)
        sigma = list(range(n_i))
        for t in range(rng.randint(0, n_i // 2)):
            a, b = points[2 * t], points[2 * t + 1]
            sigma[a], sigma[b] = b, a
        h = [[rng.randint(0, 1) for _ in range(n_i)] for _ in range(r)]
        h1, a1, h2, a2 = twin_pair_input(sigma, h)
        state = constructors.balanced_product((2,), h1, a1, h2, a2)[0]
        expected = twin_pair_code(sigma, h)
        n = n_i + r
        if len(state.Q) != n:
            mismatches.append((sigma, h, "qubits"))
            continue
        got = ftc.masks_on_positions(state)
        if bdc.key(n, *got) != bdc.key(n, *expected):
            mismatches.append((sigma, h, "code"))
    return trials, mismatches


def run(out=sys.stdout):
    members = five_qubit_member_keys()
    report = {"recorded_five_qubit_inputs": len(five_qubit_instances())}
    report["five_qubit_census"] = five_qubit_census(members)
    checked, failures = bdc.deletion_descent(5, members)
    report["descent_on_5_qubits"] = {
        "codes_with_dim_z_at_least_2": checked,
        "displays_without_descent": len(failures)}
    trials, mismatches = twin_pair_construction_checks()
    report["twin_pair_construction"] = {"trials": trials,
                                        "mismatches": len(mismatches)}
    report["status"] = ("finite check in the consumer: membership comes from "
                        "recorded inputs, exclusion from §4.75, "
                        "Proposition 12, and §4.89, Proposition 15")
    json.dump(report, out, indent=2)
    out.write("\n")
    return report


if __name__ == "__main__":
    run()
