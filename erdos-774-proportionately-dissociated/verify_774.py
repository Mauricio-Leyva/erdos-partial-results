#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #774 partial results.

Checks:
1. Theorem 1 greedy upper bound chi_d(F) <= ceil(ln|F| / ln(1/(1-delta))) + 1
   and sharp minimum counterexample size |F| >= (1-delta)^{-(t-1)} on exact
   finite sets (including powers of 2, consecutive integers {1..n}, and
   small structured sets).
2. Theorem 2 exponential scale bound 2^d - 1 <= d * M on dissociated sets
   and max(F) >= (2^{delta*|F|} - 1) / |F|.
3. Verification that alpha({0}) = 0 so rho(F) > 0 implies 0 not in F.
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
    print("[1/3] Checking Theorem 1 (greedy chi_d upper bound & min size bound)...")
    # 0 not in F whenever rho(F) > 0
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
            ub1 = math.ceil(math.log(len(F)) / math.log(1.0 / (1.0 - r))) + 1
            ub2 = math.log(len(F)) / r + 2.0
            assert t <= ub1 <= ub2 + 1e-12, f"Failed at F={F}: t={t}, ub1={ub1}, ub2={ub2}"
            min_size = (1.0 - r) ** (-(t - 1))
            assert len(F) >= min_size - 1e-12, f"Failed min size at F={F}: |F|={len(F)} < {min_size}"
            assert len(F) >= math.exp(r * (t - 1)) - 1e-12
        else:
            assert t == 1
        print(f"  F={F}: |F|={len(F)}, rho={r:.4f}, greedy_chi={t}")
    print("  PASS: Greedy bound and exponential min-size bound verified.")


def check_theorem2() -> None:
    print("[2/3] Checking Theorem 2 (2^d - 1 <= d * max D and max F lower bound)...")
    # Sharpest equality case: D = {1, 2, 4, ..., 2^(d-1)}
    for d in range(1, 12):
        D = [1 << i for i in range(d)]
        assert is_dissociated(D)
        assert (1 << d) - 1 <= d * max(D)
    # Check max F >= (2^(delta*|F|) - 1) / |F| on test sets
    for F in ([1, 2, 3, 4, 5, 6], [2, 3, 5, 7, 11, 13], [3, 5, 6, 9, 10, 12]):
        r = exact_rho(F)
        lb = (2.0 ** (r * len(F)) - 1.0) / len(F)
        assert max(F) >= lb - 1e-12
    print("  PASS: Exponential scale bounds verified.")


def check_algebraic_margins() -> None:
    print("[3/3] Checking elementary inequality ln(1/(1-delta)) >= delta on (0, 1)...")
    for i in range(1, 100):
        delta = i / 100.0
        assert math.log(1.0 / (1.0 - delta)) >= delta
    print("  PASS: ln(1/(1-delta)) >= delta verified on grid.")


def main() -> None:
    t0 = time.perf_counter()
    check_theorem1()
    check_theorem2()
    check_algebraic_margins()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #774 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
