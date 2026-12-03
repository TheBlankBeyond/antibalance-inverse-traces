#!/usr/bin/env python3
"""Recompute exact cycle, sharpness, and marginal-gain controls from the paper."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from verify_certificates import determinant, trace_inverse_by_cofactors


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def inverse(matrix):
    """Exact Gauss--Jordan inversion, independent of the cofactor evaluator."""
    n = len(matrix)
    rows = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j] != 0), None)
        require(pivot is not None, "singular test matrix")
        rows[pivot], rows[j] = rows[j], rows[pivot]
        p = rows[j][j]
        rows[j] = [entry / p for entry in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                a = rows[i][j]
                rows[i] = [value - a * pivot_value
                           for value, pivot_value in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def principal(matrix, indices):
    return [[matrix[i][j] for j in indices] for i in indices]


def row_ratios(matrix):
    return [sum(abs(value) for j, value in enumerate(row) if j != i) / row[i]
            for i, row in enumerate(matrix)]


def defect(matrix, base, i=0, j=1):
    trace = lambda idx: trace_inverse_by_cofactors(matrix, idx)
    return trace([i, j, *base]) - trace([i, *base]) - trace([j, *base]) + trace(base)


def residual(matrix, selected):
    keep = [i for i in range(len(matrix)) if i not in selected]
    return sum((row[i] for i, row in enumerate(inverse(principal(matrix, keep)))), Q(0))


def inner(left, right):
    return sum((x * y for x, y in zip(left, right)), Q(0))


def sgn(number):
    return (number > 0) - (number < 0)


def strict_sdd(matrix):
    n = len(matrix)
    return (all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
            and all(matrix[i][i] > 0 for i in range(n))
            and max(row_ratios(matrix)) < 1)


def tune_cycle(length, epsilon):
    m = length - 2
    path = [[Q(i == j) - epsilon * (abs(i-j) == 1) for j in range(m)]
            for i in range(m)]
    path_inverse = inverse(path)
    r_i = [-epsilon * row[0] for row in path_inverse]
    s_i = [-epsilon * row[-1] for row in path_inverse]
    beta = inner(r_i, s_i)
    w = beta / (2 + inner(r_i, r_i) + inner(s_i, s_i))
    x = epsilon**2 * path_inverse[0][-1] + w
    i_diag = 1 + epsilon**2 * path_inverse[0][0]
    j_diag = 1 + epsilon**2 * path_inverse[-1][-1]
    r = [-epsilon] + [Q(0)] * (m-1)
    s = [Q(0)] * (m-1) + [-epsilon]
    matrix = [[i_diag, x, *r], [x, j_diag, *s]]
    matrix.extend([[r[i], s[i], *row] for i, row in enumerate(path)])
    return matrix, -w * beta / (1 - w*w)


def cycle_sign(length, i, j):
    edge = {i, j}
    if edge == {0, 1}:
        return 1
    if edge in ({0, 2}, {1, length-1}):
        return -1
    if min(i, j) >= 2 and abs(i-j) == 1:
        return -1
    return 0


def exterior_sign(i, j):
    # Predetermined symmetric mixture of absent, positive, and negative edges.
    return (0, 1, -1)[(2 * min(i, j) + max(i, j)) % 3]


def cycle_control(length, epsilon):
    canonical, exact = tune_cycle(length, epsilon)
    require(strict_sdd(canonical), "cycle is not strict SDD")
    require(max(row_ratios(canonical)) == 2 * epsilon, "wrong cycle dominance")
    require(all(sgn(canonical[i][j]) == cycle_sign(length, i, j)
                for i, j in combinations(range(length), 2)), "wrong cycle support")
    base = list(range(2, length))
    require(defect(canonical, base) == exact < 0, "wrong tuned cycle defect")
    require(all(determinant(principal(canonical, list(range(k)))) > 0
                for k in range(1, length+1)), "nonpositive leading principal minor")

    # Use a nontrivial switch inside the cycle before adding exterior edges.
    signatures = [(-1)**(i % 3) for i in range(length)]
    switched = [[signatures[i] * signatures[j] * canonical[i][j]
                 for j in range(length)] for i in range(length)]
    require(defect(switched, base) == exact, "switch changed cycle defect")
    n = length + 3
    outside = []
    for delta in (epsilon/n, epsilon**2/n):
        expected_sign = lambda i, j: (
            signatures[i] * signatures[j] * cycle_sign(length, i, j)
            if max(i, j) < length else exterior_sign(i, j))
        completed = [[switched[i][j] if max(i, j) < length else
                      Q(1) if i == j else delta * expected_sign(i, j)
                      for j in range(n)] for i in range(n)]
        require(all(sgn(completed[i][j]) == expected_sign(i, j)
                    for i, j in combinations(range(n), 2)), "wrong completed support")
        require(strict_sdd(completed), "completion is not strict SDD")
        require(defect(completed, base) == exact, "completion changed cycle defect")
        theta = max(row_ratios(completed))
        require(2*epsilon <= theta < 2*epsilon+n*delta, "wrong completed dominance")
        outside.append({"edge_magnitude": str(delta), "theta": str(theta)})
    return {
        "cycle_length": length,
        "epsilon": str(epsilon),
        "theta": str(2*epsilon),
        "defect": str(exact),
        "completed_order": n,
        "exterior_controls": outside,
    }


def defect_identity_control(u, v, w, base_matrix, r, s):
    """Test the general, asymmetric Schur formula by principal cofactors."""
    base_inverse = inverse(base_matrix)
    r_i = [inner(row, r) for row in base_inverse]
    s_i = [inner(row, s) for row in base_inverse]
    x = w + inner(r, s_i)
    matrix = [[u + inner(r, r_i), x, *r], [x, v + inner(s, s_i), *s]]
    matrix.extend([[r[i], s[i], *row] for i, row in enumerate(base_matrix)])
    require(all(determinant(principal(matrix, list(range(k)))) > 0
                for k in range(1, len(matrix)+1)), "general control is not SPD")
    actual = defect(matrix, list(range(2, len(matrix))))
    alpha, beta, zeta = inner(r_i, r_i), inner(r_i, s_i), inner(s_i, s_i)
    formula = w*(w*(v*(1+alpha)+u*(1+zeta))-2*u*v*beta)/(u*v*(u*v-w*w))
    require(actual == formula, "wrong general block-Schur identity")
    return {"base_size": len(base_matrix), "u": str(u), "v": str(v), "w": str(w),
            "beta": str(beta), "defect": str(actual)}


def direct_bundle_quotient(matrix, indices):
    """Compute from principal inverse traces, with no two-mode reduction."""
    all_error = residual(matrix, ())
    singleton_sum = sum(all_error - residual(matrix, (i,)) for i in indices)
    joint = all_error - residual(matrix, indices)
    require(joint > 0, "nonpositive bundle gain")
    return singleton_sum / joint


def sharp_matrix(t, h, leaves):
    matrix = [
        [Q(1), t-h] + [h/leaves] * leaves,
        [t-h, Q(1)] + [h/leaves] * leaves,
    ]
    matrix.extend([[h/leaves, h/leaves] +
                   [Q(i == j) * 2*h/(t*leaves) for j in range(leaves)]
                   for i in range(leaves)])
    return matrix


def mode_formula(t, h, leaves):
    a, u = t-h, h*t/2
    p, s = 1/(1+a-2*u), 1/(1-a)
    weight = 1 + leaves*t*t/2
    return (weight*p*p+s*s) / ((p+s)*(weight*p+s)/2)


def sharp_control(t, h, leaves):
    matrix = sharp_matrix(t, h, leaves)
    require(strict_sdd(matrix), "sharpness matrix is not strict SDD")
    # The row-scaled off-diagonal part is nonnegative with each row sum t.
    # Its infinity norm and its eigenvalue on the all-ones vector both equal t.
    # This proves q=t exactly by similarity to the symmetric normalization.
    require(all(value >= 0 for row in matrix for value in row)
            and all(ratio == t for ratio in row_ratios(matrix)), "q=theta=t failed")
    direct = direct_bundle_quotient(matrix, (0, 1))
    require(direct == mode_formula(t, h, leaves) > 1-t, "wrong full-trace quotient")
    return {
        "t": str(t),
        "h": str(h),
        "leaves": leaves,
        "q": str(t),
        "theta": str(t),
        "full_trace_bundle_quotient": str(direct),
    }


def subsets(size):
    return [frozenset(combo) for count in range(size+1)
            for combo in combinations(range(size), count)]


def bundle_bound_control(t, h, leaves):
    matrix = sharp_matrix(t, h, leaves)
    require(strict_sdd(matrix) and all(ratio == t for ratio in row_ratios(matrix)),
            "q=theta=t failed for the exhaustive bundle control")
    choices = subsets(len(matrix))
    errors = {selected: residual(matrix, selected) for selected in choices}
    minimum = Q(1)
    pairs = 0
    for base in choices:
        for bundle in choices:
            if not bundle or base & bundle:
                continue
            joint = errors[base] - errors[base | bundle]
            require(joint > 0, "nonpositive bundle gain")
            singleton_sum = sum(errors[base] - errors[base | {i}] for i in bundle)
            ratio = singleton_sum / joint
            require(ratio > 1-t, "the exhaustive bundle control violates the lower bound")
            minimum = min(minimum, ratio)
            pairs += 1
    return {"t": str(t), "h": str(h), "leaves": leaves, "base_bundle_pairs": pairs,
            "minimum_checked_quotient": str(minimum)}


def pairwise_control(leaves):
    matrix = [[Q(1), Q(1, 4)] + [Q(1, 16*leaves)] * leaves,
              [Q(1, 4), Q(1)] + [Q(1, 4*leaves)] * leaves]
    matrix.extend([[Q(1, 16*leaves), Q(1, 4*leaves)] +
                   [Q(i == j, leaves) for j in range(leaves)]
                   for i in range(leaves)])
    require(strict_sdd(matrix)
            and max(row_ratios(matrix)) == Q(1, 2), "wrong pairwise matrix dominance")
    before = residual(matrix, ()) - residual(matrix, (0,))
    after = residual(matrix, (1,)) - residual(matrix, (0, 1))
    require(before == Q(17, 15) and after == Q(leaves+256, 255), "wrong marginals")
    require(before / after == Q(289, leaves+256), "wrong nested ratio")
    return {
        "leaves": leaves,
        "theta": "1/2",
        "first_marginal": str(before),
        "second_marginal": str(after),
        "nested_ratio": str(before / after),
    }


def colbrook_control():
    matrix = [[Q(5), Q(1), Q(-2)], [Q(1), Q(5), Q(-2)], [Q(-2), Q(-2), Q(6)]]
    require(strict_sdd(matrix)
            and max(row_ratios(matrix)) == Q(2, 3), "wrong Colbrook dominance")
    ground = range(3)
    sets = subsets(len(matrix))
    errors = {s: residual(matrix, s) for s in sets}
    gains = {s: errors[frozenset()] - errors[s] for s in sets}
    marginal = lambda s, i: gains[s | {i}] - gains[s]
    pairs = [s for s in sets if len(s) == 2]
    optimum = max(gains[s] for s in pairs)
    greedy_first = max(ground, key=lambda i: marginal(frozenset(), i))
    greedy_pairs = [s for s in pairs if greedy_first in s]
    require(all(gains[s]/optimum == Q(201, 215) for s in greedy_pairs)
            and greedy_first == 2, "wrong Colbrook greedy gain")
    gamma = min(sum(marginal(s, i) for i in a)/(gains[s | a]-gains[s])
                for s in sets for a in sets if a and not s & a)
    curvature = 1-min(marginal(t, i)/marginal(s, i)
                      for t in sets for s in sets if s <= t for i in ground if i not in t)
    bian = (1-(1-curvature*gamma/2)**2)/curvature
    require((gamma, curvature, bian) == (Q(558, 559), Q(4, 11), Q(3119778, 3437291)),
            "wrong Colbrook exact ratio or curvature certificate")
    return {
        "theta": "2/3",
        "budget": 2,
        "greedy_gain_ratio": "201/215",
        "submodularity_ratio": str(gamma),
        "generalized_curvature": str(curvature),
        "curvature_certificate": str(bian),
        "residuals": [{"selected": [i+1 for i in sorted(s)], "trace": str(errors[s])}
                      for s in sets],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the exact JSON results to this file")
    args = parser.parse_args()
    report = {
        "arithmetic": "Python Fraction, exact Gaussian inversion and principal cofactors",
        "block_defect_controls": [
            defect_identity_control(Q(1, 2), Q(2, 3), Q(1, 7), [], [], []),
            defect_identity_control(Q(1, 2), Q(2, 3), Q(1, 7),
                                    [[Q(3), Q(1, 2)], [Q(1, 2), Q(2)]],
                                    [Q(-1, 5), Q(2, 7)], [Q(3, 10), Q(-1, 4)]),
        ],
        "cycle_controls": [
            cycle_control(k, epsilon)
            for k in range(3, 13) for epsilon in (Q(1, 8), Q(1, 10), Q(1, 37))
        ],
        "sharpness_controls": [
            sharp_control(t, h, leaves)
            for t in (Q(1, 4), Q(1, 2), Q(7, 8))
            for h in (t/8, t/128)
            for leaves in (1, 4, 12, 24)
        ],
        "all_bundles_controls": [
            bundle_bound_control(t, t/8, leaves)
            for t in (Q(1, 4), Q(1, 2), Q(7, 8)) for leaves in (1, 2, 4)
        ],
        "pairwise_controls": [pairwise_control(leaves) for leaves in (1, 4, 12, 24)],
        "colbrook_control": colbrook_control(),
    }
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_bytes(text.encode("utf-8"))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
