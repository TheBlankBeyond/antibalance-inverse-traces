#!/usr/bin/env python3
"""Exact switching-isomorphism census for finite simple signed graphs.

Raw edge states are -1, 0, +1.  The acting group is S_n times the switching
group {+/-1}^n/{global sign}.  The script also performs an independent
Burnside count and constructs exact rational violating matrices for every
non-antibalanced class through n=4.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import defaultdict, deque
from fractions import Fraction as Q
from math import factorial
from pathlib import Path


def edges(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def edge_lookup(n):
    return {e: k for k, e in enumerate(edges(n))}


def edge_value(pattern, lookup, i, j):
    if i > j:
        i, j = j, i
    return pattern[lookup[(i, j)]]


def encode(pattern):
    # 0 < - < + for a stable lexicographic canonical form.
    rank = {0: 0, -1: 1, 1: 2}
    out = 0
    for x in pattern:
        out = 3 * out + rank[x]
    return out


def transform(pattern, n, perm, switch):
    lookup = edge_lookup(n)
    out = []
    for i, j in edges(n):
        x = edge_value(pattern, lookup, perm[i], perm[j])
        out.append(0 if x == 0 else switch[i] * switch[j] * x)
    return tuple(out)


def group_elements(n):
    for perm in itertools.permutations(range(n)):
        # Fix switch[0]=+1 to quotient the globally trivial switch.
        for tail in itertools.product((-1, 1), repeat=max(0, n - 1)):
            yield perm, (1,) + tail


def canonical(pattern, n):
    best = None
    best_code = None
    for perm, switch in group_elements(n):
        candidate = transform(pattern, n, perm, switch)
        code = encode(candidate)
        if best_code is None or code < best_code:
            best, best_code = candidate, code
    return best


def components(pattern, n):
    lookup = edge_lookup(n)
    adj = [[] for _ in range(n)]
    for i, j in edges(n):
        if edge_value(pattern, lookup, i, j):
            adj[i].append(j)
            adj[j].append(i)
    seen = set()
    comps = []
    for root in range(n):
        if root in seen:
            continue
        q = [root]
        seen.add(root)
        comp = []
        while q:
            u = q.pop()
            comp.append(u)
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        comps.append(tuple(sorted(comp)))
    return comps, adj


def canonical_cycle(vertices):
    seq = tuple(vertices)
    variants = []
    for orient in (seq, tuple(reversed(seq))):
        for k in range(len(seq)):
            variants.append(orient[k:] + orient[:k])
    return min(variants)


def simple_cycles(pattern, n):
    _, adj = components(pattern, n)
    found = set()

    def dfs(start, u, path, used):
        for v in adj[u]:
            if v == start and len(path) >= 3:
                found.add(canonical_cycle(path))
            elif v not in used and v >= start:
                dfs(start, v, path + [v], used | {v})

    for start in range(n):
        dfs(start, start, [start], {start})
    return sorted(found, key=lambda c: (len(c), c))


def cycle_sign(pattern, n, cycle):
    lookup = edge_lookup(n)
    product = 1
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        product *= edge_value(pattern, lookup, a, b)
    return product


def cycle_basis(pattern, n):
    """Fundamental cycle basis from a deterministic spanning forest."""
    lookup = edge_lookup(n)
    comps, adj = components(pattern, n)
    tree_edges = set()
    parent = {}
    for comp in comps:
        root = comp[0]
        parent[root] = None
        q = deque([root])
        while q:
            u = q.popleft()
            for v in sorted(adj[u]):
                e = tuple(sorted((u, v)))
                if v not in parent:
                    parent[v] = u
                    tree_edges.add(e)
                    q.append(v)

    def tree_path(u, v):
        ancestors = {}
        x = u
        path_u = []
        while x is not None:
            ancestors[x] = len(path_u)
            path_u.append(x)
            x = parent[x]
        path_v = []
        x = v
        while x not in ancestors:
            path_v.append(x)
            x = parent[x]
        lca = x
        return path_u[: ancestors[lca] + 1] + list(reversed(path_v))

    basis = []
    for i, j in edges(n):
        if edge_value(pattern, lookup, i, j) and (i, j) not in tree_edges:
            cyc = canonical_cycle(tree_path(i, j))
            basis.append({"vertices": list(cyc), "sign": cycle_sign(pattern, n, cyc)})
    return basis


def graph_code(pattern, n):
    """Canonical unlabeled underlying-graph bit code."""
    lookup = edge_lookup(n)
    best = None
    for perm in itertools.permutations(range(n)):
        bits = tuple(
            int(edge_value(pattern, lookup, perm[i], perm[j]) != 0)
            for i, j in edges(n)
        )
        if best is None or bits < best:
            best = bits
    return "".join(map(str, best))


def burnside_orbit_count(n):
    """Independent count using signed edge-orbits of every group element."""
    es = edges(n)
    lookup = edge_lookup(n)
    fixed_sum = 0
    for perm, switch in group_elements(n):
        # Action sends output edge e to source edge phi(e), with multiplier mu(e).
        phi = []
        mu = []
        for i, j in es:
            a, b = sorted((perm[i], perm[j]))
            phi.append(lookup[(a, b)])
            mu.append(switch[i] * switch[j])
        seen = set()
        consistent_orbits = 0
        for start in range(len(es)):
            if start in seen:
                continue
            x = start
            product = 1
            while x not in seen:
                seen.add(x)
                product *= mu[x]
                x = phi[x]
            if product == 1:
                consistent_orbits += 1
        # Each consistent edge orbit is either zero or has two nonzero sign
        # choices; an inconsistent orbit is forced to zero.
        fixed_sum += 3 ** consistent_orbits
    group_order = factorial(n) * (2 ** max(0, n - 1))
    assert fixed_sum % group_order == 0
    return fixed_sum // group_order


def matmul(a, b):
    return [
        [sum((a[i][k] * b[k][j] for k in range(len(b))), Q(0)) for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def transpose(a):
    return [list(row) for row in zip(*a)]


def inverse(a):
    n = len(a)
    if n == 0:
        return []
    aug = [list(map(Q, row)) + [Q(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if aug[r][col]), None)
        if pivot is None:
            raise ZeroDivisionError("singular")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        p = aug[col][col]
        aug[col] = [x / p for x in aug[col]]
        for r in range(n):
            if r == col:
                continue
            f = aug[r][col]
            if f:
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def determinant(a):
    n = len(a)
    if n == 0:
        return Q(1)
    m = [list(map(Q, row)) for row in a]
    det = Q(1)
    for col in range(n):
        pivot = next((r for r in range(col, n) if m[r][col]), None)
        if pivot is None:
            return Q(0)
        if pivot != col:
            m[col], m[pivot] = m[pivot], m[col]
            det = -det
        p = m[col][col]
        det *= p
        for r in range(col + 1, n):
            f = m[r][col] / p
            for j in range(col + 1, n):
                m[r][j] -= f * m[col][j]
    return det


def principal(a, idx):
    return [[a[i][j] for j in idx] for i in idx]


def trace_inverse(a, idx):
    if not idx:
        return Q(0)
    inv = inverse(principal(a, idx))
    return sum((inv[i][i] for i in range(len(inv))), Q(0))


def delta(a, base, i, j):
    base = list(base)
    return (
        trace_inverse(a, base + [i, j])
        - trace_inverse(a, base + [i])
        - trace_inverse(a, base + [j])
        + trace_inverse(a, base)
    )


def ldl_pivots(a):
    n = len(a)
    l = [[Q(0) for _ in range(n)] for _ in range(n)]
    d = [Q(0) for _ in range(n)]
    for i in range(n):
        l[i][i] = Q(1)
        d[i] = a[i][i] - sum((l[i][k] * l[i][k] * d[k] for k in range(i)), Q(0))
        if d[i] == 0:
            return d
        for j in range(i + 1, n):
            l[j][i] = (
                a[j][i] - sum((l[j][k] * l[i][k] * d[k] for k in range(i)), Q(0))
            ) / d[i]
    return d


def qjson(x):
    if isinstance(x, Q):
        return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, dict):
        return {k: qjson(v) for k, v in x.items()}
    if isinstance(x, tuple):
        return [qjson(y) for y in x]
    if isinstance(x, list):
        return [qjson(y) for y in x]
    return x


def canonical_bad_cycle_matrix(k, internal_diagonal=3):
    """Uniform rational witness ordered as endpoints 0,1 then internal path."""
    m = k - 2
    c = [[Q(0) for _ in range(m)] for _ in range(m)]
    for t in range(m):
        c[t][t] = Q(internal_diagonal)
        if t + 1 < m:
            c[t][t + 1] = c[t + 1][t] = Q(-1)
    ci = inverse(c)
    ci2 = matmul(ci, ci)
    p = ci[0][m - 1]
    alpha = ci2[0][0]
    beta = ci2[0][m - 1]
    gamma = ci2[m - 1][m - 1]
    w = beta / (Q(2) + alpha + gamma)
    x = p + w
    a = Q(1) + ci[0][0]
    b = Q(1) + ci[m - 1][m - 1]
    out = [[Q(0) for _ in range(k)] for _ in range(k)]
    out[0][0], out[1][1], out[0][1], out[1][0] = a, b, x, x
    for t in range(m):
        out[2 + t][2 + t] = c[t][t]
        if t + 1 < m:
            out[2 + t][2 + t + 1] = out[2 + t + 1][2 + t] = Q(-1)
    out[0][2] = out[2][0] = Q(-1)
    out[1][k - 1] = out[k - 1][1] = Q(-1)
    return out, {
        "p": p,
        "alpha": alpha,
        "beta": beta,
        "gamma": gamma,
        "w": w,
        "positive_edge": x,
    }


def colbrook_bad_triangle():
    # M^sharp=L^sharp+I from Colbrook (2026), strictly SDD.
    return [
        [Q(5), Q(1), Q(-2)],
        [Q(1), Q(5), Q(-2)],
        [Q(-2), Q(-2), Q(6)],
    ]


def switch_cycle_to_canonical(pattern, n, cycle):
    """Return d so path edges become negative and closing edge positive."""
    lookup = edge_lookup(n)
    d = {cycle[0]: 1}
    for u, v in zip(cycle[:-1], cycle[1:]):
        d[v] = -d[u] * edge_value(pattern, lookup, u, v)
    closing = d[cycle[-1]] * edge_value(pattern, lookup, cycle[-1], cycle[0]) * d[cycle[0]]
    assert closing == 1, "cycle was not bad"
    return d


def strict_sdd(a):
    return all(a[i][i] > sum((abs(a[i][j]) for j in range(len(a)) if j != i), Q(0)) for i in range(len(a)))


def make_class_certificate(pattern, n):
    cycles = simple_cycles(pattern, n)
    bad = [c for c in cycles if cycle_sign(pattern, n, c) != (-1) ** len(c)]
    if not bad:
        return None
    cycle = bad[0]
    k = len(cycle)
    d = switch_cycle_to_canonical(pattern, n, cycle)
    if k == 3:
        base = colbrook_bad_triangle()
        # canonical ordering: endpoints joined positively, internal vertex last.
    else:
        base, _ = canonical_bad_cycle_matrix(k, internal_diagonal=3)
    order = [cycle[0], cycle[-1]] + list(cycle[1:-1])
    matrix0 = [[Q(0) for _ in range(n)] for _ in range(n)]
    for a_pos, u in enumerate(order):
        for b_pos, v in enumerate(order):
            matrix0[u][v] = Q(d[u] * d[v]) * base[a_pos][b_pos]
    for v in range(n):
        if v not in cycle:
            matrix0[v][v] = Q(10)

    lookup = edge_lookup(n)
    cycle_edges = {tuple(sorted(e)) for e in zip(cycle, cycle[1:] + cycle[:1])}
    for exponent in range(4, 30):
        eps = Q(1, 2**exponent)
        matrix = [row[:] for row in matrix0]
        for u, v in edges(n):
            sign = edge_value(pattern, lookup, u, v)
            if sign and (u, v) not in cycle_edges:
                matrix[u][v] = matrix[v][u] = sign * eps
        pivots = ldl_pivots(matrix)
        witness_base = list(cycle[1:-1])
        value = delta(matrix, witness_base, cycle[0], cycle[-1])
        if all(p > 0 for p in pivots) and value < 0:
            leading = [determinant(principal(matrix, list(range(t)))) for t in range(1, n + 1)]
            return {
                "cycle": list(cycle),
                "base_set": witness_base,
                "i": cycle[0],
                "j": cycle[-1],
                "epsilon": eps,
                "matrix": matrix,
                "delta": value,
                "ldl_pivots": pivots,
                "leading_principal_minors": leading,
                "strict_sdd": strict_sdd(matrix),
            }
    raise RuntimeError("failed to preserve strict violation")


def census(n, certificates=False):
    es = edges(n)
    orbit_members = {}
    seen = set()
    for pattern in itertools.product((0, -1, 1), repeat=len(es)):
        if pattern in seen:
            continue
        orbit = {transform(pattern, n, perm, switch) for perm, switch in group_elements(n)}
        seen.update(orbit)
        rep = min(orbit, key=encode)
        orbit_members[rep] = len(orbit)
    burnside = burnside_orbit_count(n)
    assert len(orbit_members) == burnside
    assert sum(orbit_members.values()) == 3 ** len(es)

    classes = []
    for idx, (rep, orbit_size) in enumerate(sorted(orbit_members.items(), key=lambda kv: encode(kv[0]))):
        comps, _ = components(rep, n)
        cycles = simple_cycles(rep, n)
        bad = [c for c in cycles if cycle_sign(rep, n, c) != (-1) ** len(c)]
        cert = make_class_certificate(rep, n) if certificates and bad else None
        entry = {
            "class_id": idx,
            "representative": list(rep),
            "edge_order": es,
            "raw_orbit_size": orbit_size,
            "underlying_graph_code": graph_code(rep, n),
            "component_count": len(comps),
            "components": comps,
            "cycle_basis": cycle_basis(rep, n),
            "antibalanced": not bad,
            "shortest_bad_cycle": list(bad[0]) if bad else None,
            "bad_girth": len(bad[0]) if bad else None,
        }
        if cert:
            entry["certificate"] = qjson(cert)
            entry["minimal_base_set_size"] = len(cert["base_set"])
            entry["rational_violation"] = True
            entry["strict_sdd_violation"] = cert["strict_sdd"]
        classes.append(entry)

    anti = sum(c["antibalanced"] for c in classes)
    return {
        "n": n,
        "raw_patterns": 3 ** len(es),
        "group_order": factorial(n) * (2 ** max(0, n - 1)),
        "orbit_count": len(classes),
        "burnside_orbit_count": burnside,
        "antibalanced_classes": anti,
        "non_antibalanced_classes": len(classes) - anti,
        "orbit_size_total": sum(c["raw_orbit_size"] for c in classes),
        "classes": classes,
    }


def cycle_certificates(max_k=8):
    out = []
    for k in range(3, max_k + 1):
        matrix, params = canonical_bad_cycle_matrix(k, internal_diagonal=3)
        base = list(range(2, k))
        value = delta(matrix, base, 0, 1)
        pivots = ldl_pivots(matrix)
        leading = [determinant(principal(matrix, list(range(t)))) for t in range(1, k + 1)]
        assert value < 0 and all(p > 0 for p in pivots)
        out.append(
            qjson(
                {
                    "k": k,
                    "matrix": matrix,
                    "parameters": params,
                    "base_set": base,
                    "i": 0,
                    "j": 1,
                    "delta": value,
                    "ldl_pivots": pivots,
                    "leading_principal_minors": leading,
                    "strict_sdd": strict_sdd(matrix),
                }
            )
        )
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=4)
    parser.add_argument("--certificates-through", type=int, default=4)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = {
        "method": "raw enumeration modulo vertex permutations and signature switching",
        "independent_check": "Burnside signed-edge-orbit count",
        "censuses": [census(n, certificates=n <= args.certificates_through) for n in range(1, args.max_n + 1)],
        "canonical_bad_cycles": cycle_certificates(8),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2), encoding="utf-8", newline="\r\n")
    summary = [
        {
            key: c[key]
            for key in (
                "n",
                "raw_patterns",
                "orbit_count",
                "burnside_orbit_count",
                "antibalanced_classes",
                "non_antibalanced_classes",
                "orbit_size_total",
            )
        }
        for c in result["censuses"]
    ]
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
