#!/usr/bin/env python3
"""Independent exact verifier for census and bad-cycle certificates.

This file intentionally does not import census.py.  It recomputes determinants
with a separate fraction-preserving elimination and computes trace(A^{-1}) as
the sum of diagonal cofactors divided by det(A).
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path


def q(x):
    return Q(x)


def determinant(a):
    """Exact determinant by fraction-preserving Gaussian elimination."""
    n = len(a)
    if n == 0:
        return Q(1)
    m = [[q(x) for x in row] for row in a]
    ans = Q(1)
    for k in range(n):
        pivot = next((r for r in range(k, n) if m[r][k]), None)
        if pivot is None:
            return Q(0)
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
            ans = -ans
        p = m[k][k]
        ans *= p
        for r in range(k + 1, n):
            factor = m[r][k] / p
            for c in range(k + 1, n):
                m[r][c] -= factor * m[k][c]
    return ans


def principal(a, idx):
    return [[a[i][j] for j in idx] for i in idx]


def delete_index(a, k):
    return [[x for j, x in enumerate(row) if j != k] for i, row in enumerate(a) if i != k]


def trace_inverse_by_cofactors(a, idx):
    if not idx:
        return Q(0)
    b = principal(a, idx)
    det = determinant(b)
    assert det != 0
    return sum((determinant(delete_index(b, k)) for k in range(len(b))), Q(0)) / det


def delta(a, base, i, j):
    base = list(base)
    return (
        trace_inverse_by_cofactors(a, base + [i, j])
        - trace_inverse_by_cofactors(a, base + [i])
        - trace_inverse_by_cofactors(a, base + [j])
        + trace_inverse_by_cofactors(a, base)
    )


def edge_order(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def verify_matrix_certificate(rep, cert, n):
    a = [[q(x) for x in row] for row in cert["matrix"]]
    assert len(a) == n and all(len(row) == n for row in a)
    assert all(a[i][j] == a[j][i] for i in range(n) for j in range(n))
    for state, (i, j) in zip(rep, edge_order(n)):
        state = int(state)
        if state == 0:
            assert a[i][j] == 0
        else:
            assert a[i][j] * state > 0
    # Sylvester criterion, independently recomputed.
    minors = [determinant(principal(a, list(range(k)))) for k in range(1, n + 1)]
    assert all(x > 0 for x in minors)
    assert [str(x) for x in minors] == cert["leading_principal_minors"]
    # A second SPD proof for every census witness: positive strict diagonal dominance.
    assert all(a[i][i] > sum((abs(a[i][j]) for j in range(n) if j != i), Q(0)) for i in range(n))
    value = delta(a, cert["base_set"], cert["i"], cert["j"])
    assert value == q(cert["delta"]) and value < 0
    return value


def verify_cycle_certificate(cert):
    k = int(cert["k"])
    a = [[q(x) for x in row] for row in cert["matrix"]]
    minors = [determinant(principal(a, list(range(t)))) for t in range(1, k + 1)]
    assert all(x > 0 for x in minors)
    value = delta(a, cert["base_set"], cert["i"], cert["j"])
    assert value == q(cert["delta"]) and value < 0
    beta = q(cert["parameters"]["beta"])
    w = q(cert["parameters"]["w"])
    # The construction has u=v=1 and w=beta/(2+alpha+gamma).
    predicted = -w * beta / (1 - w * w)
    assert value == predicted
    return value


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("artifact", type=Path)
    args = parser.parse_args()
    data = json.loads(args.artifact.read_text(encoding="utf-8"))
    verified = 0
    for census in data["censuses"]:
        assert census["orbit_count"] == census["burnside_orbit_count"]
        assert census["orbit_size_total"] == census["raw_patterns"]
        n = int(census["n"])
        for cls in census["classes"]:
            if cls["antibalanced"]:
                assert "certificate" not in cls
            else:
                verify_matrix_certificate(cls["representative"], cls["certificate"], n)
                assert cls["minimal_base_set_size"] == cls["bad_girth"] - 2
                verified += 1
    cycle_values = [str(verify_cycle_certificate(c)) for c in data["canonical_bad_cycles"]]
    print(json.dumps({"verified_non_antibalanced_classes": verified, "cycle_deltas_C3_to_C8": cycle_values}, indent=2))


if __name__ == "__main__":
    main()
