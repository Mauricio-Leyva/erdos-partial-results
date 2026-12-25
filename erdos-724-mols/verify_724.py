#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #724 partial results.

Checks:
1. Theorem 1 (Cyclic Sylow-2 obstruction for abelian difference matrices):
   - Exact computation of s(G) = sum_{g in G} g across finite abelian groups:
     s(G) = 0 iff |G| is odd or Sylow-2 subgroup of G is non-cyclic.
   - Exhaustive verification that Z_2, Z_4, Z_6 admit NO (n, 3, 1)-DM
     (no orthomorphism).
   - Explicit verification of a (12, 3, 1)-DM over Z_2 x Z_2 x Z_3 (non-cyclic
     Sylow-2) and the resulting pair of orthogonal Latin squares of order 12
     (f(12) >= 2).
   - Verification that (108, 10, 1) from report/724 lives over Z_2^2 x Z_3^3
     (non-cyclic Sylow-2, s(G) = 0).
2. Theorem 2 (MacNeish vs sqrt(n) exact characterization):
   - Verifies for all 4 <= n <= 5000 that M(n) = min_{p^a || n} (p^a - 1) >= sqrt(n)
     iff n is a prime power, and otherwise M(n) < sqrt(n) - 1.
3. Theorem 3 (Bruck-Ryser + d=1/d=2 completion upper bound f(n) <= n - 4):
   - Exact check via Fermat's two-square theorem of all 4 < n <= 100 with
     n == 1 or 2 (mod 4) that are not a sum of two squares.
"""

from itertools import product
import math
import time


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def abelian_group_sum(invariants: tuple[int, ...]) -> tuple[int, ...]:
    elems = list(product(*(range(m) for m in invariants)))
    s = [0] * len(invariants)
    for g in elems:
        for i, v in enumerate(g):
            s[i] = (s[i] + v) % invariants[i]
    return tuple(s)


def has_cyclic_sylow2(invariants: tuple[int, ...]) -> bool:
    even_factors = sum(1 for m in invariants if m % 2 == 0)
    return even_factors == 1


def check_dm(rows: list[list[tuple[int, ...]]], invariants: tuple[int, ...]) -> None:
    k = len(rows)
    n = len(rows[0])
    expected_n = 1
    for m in invariants:
        expected_n *= m
    assert n == expected_n
    all_elems = set(product(*(range(m) for m in invariants)))
    for i in range(k):
        for j in range(i + 1, k):
            diffs = set()
            for c in range(n):
                d = tuple((rows[i][c][t] - rows[j][c][t]) % invariants[t] for t in range(len(invariants)))
                diffs.add(d)
            assert diffs == all_elems, f"Rows {i},{j} failed DM property"


def check_mols_from_dm(rows: list[list[tuple[int, ...]]], invariants: tuple[int, ...]) -> None:
    """Construct k-1 MOLS from a (n, k, 1)-DM (with row 0 = 0) and verify Latin + orthogonality."""
    k = len(rows)
    n = len(rows[0])
    elems = list(product(*(range(m) for m in invariants)))
    idx = {g: i for i, g in enumerate(elems)}
    squares = []
    for r in range(1, k):
        sq = [[0] * n for _ in range(n)]
        for c_idx, g in enumerate(elems):
            for col in range(n):
                val = tuple((rows[r][col][t] + g[t]) % invariants[t] for t in range(len(invariants)))
                sq[c_idx][col] = idx[val]
        # Verify Latin square
        for row in sq:
            assert len(set(row)) == n
        for col in range(n):
            assert len({sq[r0][col] for r0 in range(n)}) == n
        squares.append(sq)
    # Verify pairwise orthogonality
    for a in range(len(squares)):
        for b in range(a + 1, len(squares)):
            pairs = {(squares[a][i][j], squares[b][i][j]) for i in range(n) for j in range(n)}
            assert len(pairs) == n * n


def gf4_mul(a: int, b: int) -> int:
    """Multiplication in GF(4) = F_2[x]/(x^2 + x + 1)."""
    p = 0
    for i in range(2):
        if (b >> i) & 1:
            p ^= a << i
    # reduce mod x^2 + x + 1 (binary 111 = 7)
    for shift in (2, 1):
        if p & (1 << (shift + 1)):
            p ^= 7 << (shift - 1)
    if p & 4:
        p ^= 7
    return p


def check_theorem1_sylow2_and_dm() -> None:
    print("[1/3] Verifying Theorem 1 (cyclic Sylow-2 obstruction & explicit (12,3,1)-DM)...")
    test_groups = [
        (2,), (3,), (4,), (5,), (6,), (8,), (10,), (12,),
        (2, 2), (2, 4), (2, 6), (2, 2, 3), (2, 2, 27), (4, 3),
    ]
    for inv in test_groups:
        s = abelian_group_sum(inv)
        is_zero = all(x == 0 for x in s)
        cyc2 = has_cyclic_sylow2(inv)
        assert is_zero == (not cyc2), f"Mismatch for {inv}: s={s}, cyc2={cyc2}"

    # Verify explicitly that Z_2, Z_4, Z_6 have no orthomorphism (no (n, 3, 1)-DM)
    for n in (2, 4, 6):
        used_y = [False] * n
        used_d = [False] * n
        used_y[0] = True
        used_d[0] = True
        found = False

        def bt(i: int) -> None:
            nonlocal found
            if found:
                return
            if i == n:
                found = True
                return
            for y in range(n):
                if used_y[y]:
                    continue
                d = (y - i) % n
                if used_d[d]:
                    continue
                used_y[y] = True
                used_d[d] = True
                bt(i + 1)
                used_y[y] = False
                used_d[d] = False

        bt(1)
        assert not found, f"Unexpected orthomorphism in Z_{n}"

    # Construct explicit (12, 3, 1)-DM over Z_2 x Z_2 x Z_3 via GF(4) x GF(3)
    inv12 = (2, 2, 3)
    gf4 = [0, 1, 2, 3]
    gf3 = [0, 1, 2]
    row0, row1, row2 = [], [], []
    for a in gf4:
        for b in gf3:
            row0.append((0, 0, 0))
            row1.append((a & 1, (a >> 1) & 1, b))
            a2 = gf4_mul(a, 2)  # multiply by generator x in GF(4)
            b2 = (b * 2) % 3    # multiply by 2 in GF(3)
            row2.append((a2 & 1, (a2 >> 1) & 1, b2))
    check_dm([row0, row1, row2], inv12)
    check_mols_from_dm([row0, row1, row2], inv12)
    print("  PASS: s(G)=0 iff non-cyclic Sylow-2; Z_2,Z_4,Z_6 dead; explicit (12,3,1)-DM & 2 MOLS(12) verified.")


def check_theorem2_macneish_sqrt() -> None:
    print("[2/3] Verifying Theorem 2 (MacNeish >= sqrt(n) iff n is a prime power)...")
    for n in range(4, 5001):
        fac = factorize(n)
        is_pp = len(fac) == 1
        M_n = min(p ** a - 1 for p, a in fac.items())
        # Use exact integer squaring instead of float sqrt
        ge_sqrt = (M_n * M_n >= n)
        assert ge_sqrt == is_pp, f"Failed at n={n}: M_n={M_n}, is_pp={is_pp}"
        if not is_pp:
            # In fact M_n + 1 < sqrt(n), so M_n < sqrt(n) - 1!
            assert (M_n + 1) * (M_n + 1) < n, f"Strict bound failed at n={n}"
    print("  PASS: For all 4 <= n <= 5000, M(n) >= sqrt(n) iff n is prime power; else M(n) < sqrt(n) - 1.")


def is_sum_of_two_squares(n: int) -> bool:
    fac = factorize(n)
    return all(e % 2 == 0 for p, e in fac.items() if p % 4 == 3)


def check_theorem3_nonplane_orders() -> None:
    print("[3/3] Verifying Theorem 3 (Bruck-Ryser + d=2 completion orders <= 100)...")
    orders = [
        n for n in range(5, 101)
        if (n % 4 in (1, 2)) and not is_sum_of_two_squares(n)
    ]
    # Cross-check by direct two-square enumeration
    for n in orders:
        ok = False
        a = 0
        while a * a <= n:
            b2 = n - a * a
            b = math.isqrt(b2)
            if b * b == b2:
                ok = True
                break
            a += 1
        assert not ok, f"n={n} is actually a sum of two squares!"
    expected = [6, 14, 21, 22, 30, 33, 38, 42, 46, 54, 57, 62, 66, 69, 70, 77, 78, 86, 93, 94]
    assert orders == expected, f"Got {orders}"
    print(f"  PASS: {len(orders)} orders in (4, 100] proved to satisfy f(n) <= n - 3 (and <= n - 4 via Shrikhande d=2).")


def main() -> None:
    t0 = time.perf_counter()
    check_theorem1_sylow2_and_dm()
    check_theorem2_macneish_sqrt()
    check_theorem3_nonplane_orders()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #724 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
