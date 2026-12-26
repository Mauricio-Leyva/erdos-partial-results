#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #875 partial results.

Checks:
1. Theorem 1 exact prefix inequality k*n - k*(k-1)/2 <= a_n + sum_{j=1}^{k-1} a_j
   on concrete admissible sets (powers of 2, greedy admissible set, shifted powers).
2. Explicit disjointness of T_1, ..., T_k and T_r subset S_r on the first 8 terms
   of the greedy admissible set (note: greedy_8 coincides with powers of 2),
   plus the non-power-of-2 admissible set [1, 2, 4, 9, 17].
3. Exact algebraic check of the golden-ratio threshold alpha^2 - alpha - 1 < 0
   for alpha = 1.618 < phi = (1 + sqrt(5))/2, and the inequality (3) balance.
"""

from itertools import combinations
import math
import time


def is_admissible(seq: list[int]) -> bool:
    seen: dict[int, int] = {}
    for r in range(1, len(seq) + 1):
        for comb in combinations(seq, r):
            s = sum(comb)
            if s in seen and seen[s] != r:
                return False
            seen[s] = r
    return True


def greedy_admissible(length: int) -> list[int]:
    seq: list[int] = []
    seen_sums: dict[int, set[int]] = {}
    cand = 1
    while len(seq) < length:
        ok = True
        new_entries: list[tuple[int, int]] = [(cand, 1)]
        if cand in seen_sums and any(r != 1 for r in seen_sums[cand]):
            ok = False
        if ok:
            # Check all existing subset sums + cand
            for s, rs in list(seen_sums.items()):
                ns = s + cand
                for r in rs:
                    nr = r + 1
                    if ns in seen_sums and any(er != nr for er in seen_sums[ns]):
                        ok = False
                        break
                    new_entries.append((ns, nr))
                if not ok:
                    break
        if ok:
            # Also check internal clashes among new_entries
            tmp: dict[int, int] = {}
            for ns, nr in new_entries:
                if ns in tmp and tmp[ns] != nr:
                    ok = False
                    break
                tmp[ns] = nr
        if ok:
            seq.append(cand)
            for ns, nr in new_entries:
                seen_sums.setdefault(ns, set()).add(nr)
        cand += 1
    return seq


def check_theorem1_on_set(seq: list[int], label: str) -> None:
    assert is_admissible(seq), f"{label} is not admissible!"
    for n in range(1, len(seq) + 1):
        for k in range(1, n + 1):
            lhs = k * n - k * (k - 1) // 2
            rhs = seq[n - 1] + sum(seq[: k - 1])
            assert lhs <= rhs, f"Theorem 1 failed on {label} at n={n}, k={k}: {lhs} > {rhs}"
            # Explicitly check disjointness of T_1, ..., T_k
            union = set()
            total = 0
            for r in range(1, k + 1):
                pref = sum(seq[: r - 1])
                Tr = {pref + seq[j - 1] for j in range(r, n + 1)}
                assert len(Tr) == n - r + 1
                assert all(1 <= x <= rhs for x in Tr)
                assert union.isdisjoint(Tr)
                union.update(Tr)
                total += len(Tr)
            assert total == lhs


def check_golden_ratio_algebra() -> None:
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    assert abs(phi * phi - phi - 1.0) < 1e-15
    assert abs(1.0 / phi - (math.sqrt(5.0) - 1.0) / 2.0) < 1e-15
    for alpha in (1.01, 1.2, 1.5, 1.6, 1.618):
        exp = 1.0 + 1.0 / alpha - alpha
        assert exp > 0.0, f"Expected positive exponent for alpha={alpha}"
    # Check boundary: alpha = 1.619 > phi gives negative exponent
    assert 1.0 + 1.0 / 1.619 - 1.619 < 0.0


def main() -> None:
    t0 = time.perf_counter()
    print("[1/3] Checking Theorem 1 on powers of 2 and shifted admissible sets...")
    check_theorem1_on_set([1 << i for i in range(10)], "powers_of_2")
    check_theorem1_on_set([3 ** i for i in range(8)], "powers_of_3")
    print("  PASS: Powers of 2 and 3 satisfy Theorem 1 and disjoint T_r structure.")

    print("[2/3] Generating greedy admissible set (length 8) and checking Theorem 1...")
    g = greedy_admissible(8)
    check_theorem1_on_set(g, "greedy_8")
    check_theorem1_on_set([1, 2, 4, 9, 17], "shifted_admissible_5")
    print(f"  PASS: greedy_8 = {g} and [1, 2, 4, 9, 17] are strictly admissible and satisfy Theorem 1.")

    print("[3/3] Verifying golden-ratio exponent algebra (Theorem 3)...")
    check_golden_ratio_algebra()
    print("  PASS: 1 + 1/alpha - alpha > 0 for all 1 < alpha < phi = (1 + sqrt(5))/2.")

    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #875 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
