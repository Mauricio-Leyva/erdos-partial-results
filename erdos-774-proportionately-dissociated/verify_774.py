#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #774 partial results.

Checks:
1. Sharpened Theorem 1 greedy upper bound:
   chi_d(F) <= floor(ln|F| / ln(1/(1-delta))) + 1 <= ln|F|/delta + 1
   and min counterexample size |F| >= (1-delta)^{-(t-1)} >= exp(delta*(t-1)).
2. Theorem 2a pigeonhole bound: 2^d - 1 <= sum(D) <= d * max(D).
3. Theorem 2b exact discrete variance bound (Erdős-Moser order 2^d / sqrt(d)):
   sum_{a in D} a^2 >= (4^d - 1) / 3  (exact equality on powers of 2!)
   and max(D) >= sqrt((4^d - 1) / (3*d)),
   yielding max(F) >= sqrt((4^d0 - 1) / (3*d0)) where d0 = ceil(delta * |F|).
"""

from itertools import combinations
import math
import time


def is_dissociated(elems: list[int]) -> bool:
    seen = {0}
    for x in elems:
        new_sums = set()
        for s in seen:
            ns = s + x
            if ns in seen:
                return False
            new_sums.add(ns)
        seen.update(new_sums)
    return True


def alpha(F: list[int]) -> int:
    """Exact max size of a dissociated subset of F (small F)."""
    n = len(F)
    for k in range(n, 0, -1):
        for comb in combinations(F, k):
            if is_dissociated(list(comb)):
                return k
    return 0


def greedy_chi_upper(F: list[int]) -> int:
    rem = list(F)
    colors = 0
    while rem:
        n = len(rem)
        chosen = None
        for k in range(n, 0, -1):
            for comb in combinations(rem, k):
                if is_dissociated(list(comb)):
                    chosen = set(comb)
                    break
            if chosen is not None:
                break
        assert chosen is not None
        rem = [x for x in rem if x not in chosen]
        colors += 1
    return colors


def exact_rho(F: list[int]) -> float:
    n = len(F)
    best = 1.0
    for k in range(1, n + 1):
        for comb in combinations(F, k):
            r = alpha(list(comb)) / k
            if r < best:
                best = r
    return best


def check_theorem1() -> None:
    print("[1/3] Checking sharpened Theorem 1 (floor greedy bound & min size bound)...")
    assert alpha([0]) == 0
    test_sets = [
        [1, 2, 3, 4, 5, 6],
        [1, 2, 3, 4, 5, 6, 7],
        [1, 2, 4, 8, 16, 32],
        [2, 3, 5, 7, 11, 13],
        [3, 5, 6, 9, 10, 12],
    ]
    for F in test_sets:
        r = exact_rho(F)
        assert r > 0.0
        t = greedy_chi_upper(F)
        if r < 1.0:
            ub1 = math.floor(math.log(len(F)) / math.log(1.0 / (1.0 - r))) + 1
            ub2 = math.log(len(F)) / r + 1.0
            assert t <= ub1 <= ub2 + 1e-12, f"Failed at F={F}: t={t}, ub1={ub1}, ub2={ub2}"
            min_size = (1.0 - r) ** (-(t - 1))
            assert len(F) >= min_size - 1e-12
            assert len(F) >= math.exp(r * (t - 1)) - 1e-12
        else:
            assert t == 1
        print(f"  F={F}: |F|={len(F)}, rho={r:.4f}, greedy_chi={t}")
    print("  PASS: Sharpened floor greedy bound and min-size bound verified.")


def check_theorem2_variance() -> None:
    print("[2/3] Checking Theorem 2 exact variance bound 3 * sum(a^2) >= 4^d - 1...")
    # Tightness check: exact equality on powers of 2
    for d in range(1, 12):
        D = [1 << i for i in range(d)]
        assert is_dissociated(D)
        assert (1 << d) - 1 == sum(D) <= d * max(D)
        assert 3 * sum(a * a for a in D) == (4 ** d) - 1
        assert (4 ** d) - 1 <= 3 * d * (max(D) ** 2)
    # Non-power-of-2 dissociated sets (Conway-Guy style small sets)
    for D in ([3, 5, 6, 7], [6, 9, 11, 12, 13], [11, 17, 20, 22, 23, 24]):
        assert is_dissociated(D)
        d = len(D)
        assert 3 * sum(a * a for a in D) >= (4 ** d) - 1
        assert (4 ** d) - 1 <= 3 * d * (max(D) ** 2)
    # Check max(F) >= sqrt((4^d0 - 1) / (3*d0)) with d0 = ceil(rho*|F|)
    for F in ([1, 2, 3, 4, 5, 6], [2, 3, 5, 7, 11, 13], [3, 5, 6, 9, 10, 12]):
        r = exact_rho(F)
        d0 = math.ceil(r * len(F) - 1e-12)
        lb_var = math.sqrt(((4 ** d0) - 1) / (3.0 * d0))
        lb_old = ((2 ** (r * len(F))) - 1.0) / len(F)
        assert max(F) >= lb_var - 1e-12
        assert lb_var >= lb_old - 1e-12
    print("  PASS: Exact variance bound (tight for powers of 2) and max F lower bound verified.")


def check_algebraic_margins() -> None:
    print("[3/3] Checking elementary inequalities ln(1/(1-delta)) >= delta and monotonicity...")
    for i in range(1, 100):
        delta = i / 100.0
        assert math.log(1.0 / (1.0 - delta)) >= delta
    # Check (4^d - 1)/(3*d) is strictly increasing in d >= 1
    prev = 0.0
    for d in range(1, 25):
        cur = ((4 ** d) - 1) / (3.0 * d)
        assert cur > prev
        prev = cur
    print("  PASS: Algebraic margins and monotonicity verified.")


def main() -> None:
    t0 = time.perf_counter()
    check_theorem1()
    check_theorem2_variance()
    check_algebraic_margins()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #774 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
