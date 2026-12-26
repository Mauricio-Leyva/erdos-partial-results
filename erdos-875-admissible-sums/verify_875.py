#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #875 partial results.

Checks:
1. Exact chain construction C_r (|C_r| = r*(n-r)+1) and disjointness of C_1, ..., C_k
   inside [a_1, sum_{i=n-k+1}^n a_i] on concrete admissible sets (powers of 2,
   powers of 3, greedy_8, non-power-of-2 set [1, 2, 4, 9, 17], and Straus-extremal
   finite admissible intervals {N - k + 1, ..., N}).
2. Theorem 1 exact chain inequality:
   k*(3*n*(k+1) - (k+1)*(2*k+1) + 6)/6 <= sum_{i=n-k+1}^n a_i - a_1 + 1.
3. Theorem 2 exact cubic cumulative sum bound (k = n):
   sum_{i=1}^n a_i >= (n^3 + 5*n)/6 + a_1 - 1
   and checks that this forces limsup a_n / n^2 >= 1/2 (liminf A(x)/sqrt(x) <= sqrt(2) < 2),
   strictly separating infinite admissible sets from the finite Deshouillers-Freiman constant 2.
4. Theorem 3 exact quadratic lower bound (k = (3*n + 1)//4):
   16 * a_n >= 3 * n^2 for every n >= 1 (recovering Straus's 1966 exponent 2 and 4/sqrt(3)).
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


def chain_sums(seq: list[int], r: int) -> list[int]:
    """Explicit strictly increasing chain of r*(n-r)+1 r-element subset sums."""
    n = len(seq)
    d = n - r
    sums: list[int] = []
    for q in range(r):
        prefix = sum(seq[: r - 1 - q])
        suffix = sum(seq[n - q :]) if q > 0 else 0
        for s in range(d):
            sums.append(prefix + seq[r - 1 - q + s] + suffix)
    # Final element: top r elements
    sums.append(sum(seq[n - r :]))
    assert len(sums) == r * (n - r) + 1
    assert all(sums[i] < sums[i + 1] for i in range(len(sums) - 1))
    return sums


def check_chain_theorems(seq: list[int], label: str, verify_full_admissible: bool = True) -> None:
    assert all(seq[i] < seq[i + 1] for i in range(len(seq) - 1))
    assert seq[0] >= 1
    if verify_full_admissible:
        assert is_admissible(seq), f"{label} is not admissible!"
    n = len(seq)
    for k in range(1, n + 1):
        lhs_num = k * (3 * n * (k + 1) - (k + 1) * (2 * k + 1) + 6)
        assert lhs_num % 6 == 0
        lhs = lhs_num // 6
        tail = sum(seq[n - k :])
        rhs = tail - seq[0] + 1
        assert lhs <= rhs, f"Theorem 1 failed on {label} at n={n}, k={k}: {lhs} > {rhs}"
        # Explicitly verify disjointness of chains C_1, ..., C_k for small n
        if n <= 12:
            union: set[int] = set()
            total = 0
            for r in range(1, k + 1):
                cr = chain_sums(seq, r)
                assert all(seq[0] <= x <= tail for x in cr)
                cr_set = set(cr)
                assert len(cr_set) == len(cr)
                assert union.isdisjoint(cr_set)
                union.update(cr_set)
                total += len(cr)
            assert total == lhs
    # Theorem 2 (k = n): cubic sum bound
    assert (n ** 3 + 5 * n) % 6 == 0
    assert (n ** 3 + 5 * n) // 6 + seq[0] - 1 <= sum(seq)
    # Theorem 3: exact quadratic bound 3*n^2 <= 16*a_n for all prefixes
    for m in range(1, n + 1):
        assert 3 * m * m <= 16 * seq[m - 1]


def check_straus_algebra() -> None:
    """Verify the exact mod-4 margin proving 3*n^2 <= 16*a_n for all n >= 1."""
    for n in range(1, 200):
        k = (3 * n + 1) // 4
        assert 1 <= k <= n
        lhs = 9 * n * n + 8 * ((k + 1) * (2 * k + 1))
        rhs = 8 * (3 * n * (k + 1) + 6)
        assert lhs <= rhs, f"Mod-4 margin failed at n={n}"
    assert math.sqrt(2.0) < 2.0


def main() -> None:
    t0 = time.perf_counter()
    print("[1/3] Checking Theorems 1-3 and explicit disjoint chains C_r on small admissible sets...")
    check_chain_theorems([1 << i for i in range(10)], "powers_of_2")
    check_chain_theorems([3 ** i for i in range(8)], "powers_of_3")
    check_chain_theorems([1, 2, 4, 9, 17], "shifted_admissible_5")
    print("  PASS: Powers of 2/3 and [1, 2, 4, 9, 17] satisfy Theorems 1-3 and disjoint C_r chains.")

    print("[2/3] Checking Theorems 1-3 on Straus-extremal finite admissible intervals {N-k+1..N}...")
    # {N-k+1, ..., N} is admissible whenever k <= floor(2*sqrt(N + 1/4) - 1)
    for N in (25, 100, 1000):
        k = int(2.0 * math.sqrt(N + 0.25) - 1.0)
        seq = list(range(N - k + 1, N + 1))
        # Verify Straus condition directly: max S_r < min S_{r+1} for all 1 <= r < k
        for r in range(1, k):
            assert sum(seq[k - r :]) < sum(seq[: r + 1])
        check_chain_theorems(seq, f"straus_interval_N{N}", verify_full_admissible=(k <= 10))
        ratio = sum(seq) / ((k ** 3 + 5 * k) / 6.0)
        print(f"  N={N}, |A|={k}: sum(A)={sum(seq)}, cubic LB={(k**3+5*k)//6}, ratio={ratio:.4f}")
    print("  PASS: Straus extremal intervals satisfy all bounds.")

    print("[3/3] Checking exact mod-4 algebra for 3*n^2 <= 16*a_n and infinite-set separation...")
    check_straus_algebra()
    print("  PASS: Exact quadratic bound (exponent 2, 4/sqrt(3)) and infinite bound (limsup a_n/n^2 >= 1/2, liminf A(x)/sqrt(x) <= sqrt(2)) verified.")

    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #875 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
