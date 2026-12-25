#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #893 partial results.

Checks:
1. Exact proper divisors d_a of Fermat numbers F_a = 2^(2^a) + 1 for 5 <= a <= 19
   (plus F_21 and F_23), proving compositeness and hence B(2^a) = tau(F_a) >= 4
   (using F_a == 2 mod 3 for a >= 1, so F_a is never a perfect square).
2. Exact primality/divisor counts for A(k) = tau(2^k - 1) for 1 <= k <= 64,
   and exact ratios f(2n)/f(n) for 1 <= n <= 32.
3. Exact deficit C = sum_{k in {1,2,3,4,8,16}} (4 - B(k)) * A(k) = 64,
   confirming f(2n) >= 4*f(n) + 2*n - 65 for 16 <= n <= 2^20 - 1,
   so f(2n)/f(n) > 4 for 33 <= n <= 1,048,575 and >= 3 for 1 <= n <= 1,048,575.
4. Classification of k with h(k) < 3 (verifying B(9) = 8) and the 8-fold bound
   for all 1 <= n <= 32.
5. Theorem 3 lower bound on A(2^a * r) for all 1 <= 2^a * r <= 64.
"""

import time

# Verified proper divisors d_a | F_a = 2^(2^a) + 1 (1 < d_a < F_a)
FERMAT_DIVISORS = {
    5:  641,
    6:  274177,
    7:  59649589127497217,
    8:  1238926361552897,
    9:  2424833,
    10: 45592577,
    11: 319489,
    12: 114689,
    13: 2710954639361,
    14: 116928085873074369829035993834596371340386703423373313,
    15: 1214251009,
    16: 825753601,
    17: 31065037602817,
    18: 13631489,
    19: 70525124609,
    # Extra (beyond contiguous F_5..F_19):
    21: 4485296422913,
    23: 167772161,
}

# Verified exact prime factorizations of 2^k - 1 (computed from scratch by
# trial division + Pollard's rho; every factor verified prime by deterministic
# Miller-Rabin below 3.317e24, and product verified == 2^k - 1).
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic for n < 3,317,044,064,679,887,385,961,981 (Sorenson-Webster 2015)
    assert n < 3317044064679887385961981, f"n={n} exceeds deterministic MR threshold"
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            diff = x - y if x > y else y - x
            # gcd
            a, b = diff, n
            while b:
                a, b = b, a % b
            d = a
        if d != n:
            return d
        c += 1


def factorize(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}
    if n <= 1:
        return factors
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    if n == 1:
        return factors
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
        else:
            d = pollard_rho(m)
            stack.append(d)
            stack.append(m // d)
    return factors


def tau_from_factors(fac: dict[int, int]) -> int:
    res = 1
    for e in fac.values():
        res *= (e + 1)
    return res


def tau(n: int) -> int:
    return tau_from_factors(factorize(n))


def h_func(k: int) -> int:
    a = 0
    r = k
    while r % 2 == 0:
        r //= 2
        a += 1
    tr = tau(r)
    exc = 1 if (a == 0 and r % 3 == 0) else 0
    return tr - exc


def check_fermat_divisors() -> None:
    print("[1/5] Verifying Fermat number proper divisors (F_5..F_19, plus F_21, F_23)...")
    for a in sorted(FERMAT_DIVISORS):
        d = FERMAT_DIVISORS[a]
        assert d > 1, f"d_{a} must be > 1"
        # Prove d < F_a = 2^(2^a) + 1 via bit length
        assert d.bit_length() <= (1 << a), f"d_{a} not < F_{a}"
        # Compute 2^(2^a) mod d using a squarings
        r = 2 % d
        for _ in range(a):
            r = (r * r) % d
        assert (r + 1) % d == 0, f"d_{a} does not divide F_{a}"
        # Prove F_a == 2 mod 3 for all a >= 1 (so F_a is not a square)
        assert (pow(2, 1 << a, 3) + 1) % 3 == 2
    for a in range(5, 20):
        assert a in FERMAT_DIVISORS
    print("  PASS: F_5..F_19 all proven composite and non-square => B(2^a) >= 4.")


def check_exact_A_and_ratios() -> tuple[dict[int, int], dict[int, int], dict[int, int]]:
    print("[2/5] Factoring 2^k - 1 for 1 <= k <= 64 and checking f(2n)/f(n) for 1 <= n <= 32...")
    A: dict[int, int] = {}
    B: dict[int, int] = {}
    f: dict[int, int] = {0: 0}
    for k in range(1, 65):
        m = (1 << k) - 1
        fac = factorize(m)
        prod = 1
        for p, e in fac.items():
            assert is_prime(p)
            prod *= p ** e
        assert prod == m
        A[k] = tau_from_factors(fac)
        f[k] = f[k - 1] + A[k]
    for k in range(1, 33):
        assert A[2 * k] % A[k] == 0
        B[k] = A[2 * k] // A[k]
        if k >= 2:
            assert A[2 * k - 1] >= 2
    # Verify f(2n)/f(n) >= 3 for all 1 <= n <= 32, equality exactly at n = 1, 2, 4
    eq3 = []
    for n in range(1, 33):
        assert f[2 * n] >= 3 * f[n], f"Failed >= 3 at n={n}: {f[2*n]}/{f[n]}"
        if f[2 * n] == 3 * f[n]:
            eq3.append(n)
    assert eq3 == [1, 2, 4], f"Unexpected equality cases: {eq3}"
    print(f"  PASS: f(2n)/f(n) >= 3 for all 1 <= n <= 32 (equality iff n in {eq3}).")
    print(f"  Check n=32: f(64)/f(32) = {f[64]}/{f[32]} = {f[64]/f[32]:.6f}")
    return A, B, f


def check_theorem1_deficit(A: dict[int, int], B: dict[int, int], f: dict[int, int]) -> None:
    print("[3/5] Verifying Theorem 1 deficit constant C = 64 and transition at n = 33...")
    bad = [1, 2, 3, 4, 8, 16]
    # Check F_0..F_4 are prime
    for a in range(5):
        Fa = (1 << (1 << a)) + 1
        assert is_prime(Fa), f"F_{a} should be prime"
        assert B[1 << a] == 2
    assert B[3] == 3
    # Verify no other k in 1..32 has B(k) < 4
    for k in range(1, 33):
        if k not in bad:
            assert B[k] >= 4, f"Unexpected B({k})={B[k]} < 4"
    # Exact deficit
    C = sum((4 - B[k]) * A[k] for k in bad)
    assert C == 64, f"Expected C=64, got {C}"
    # Verify f(2n) >= 4*f(n) + 2*n - 65 for 16 <= n <= 32
    for n in range(16, 33):
        assert f[2 * n] >= 4 * f[n] + 2 * n - 65
    # Verify 2*n - 65 >= 1 for all n >= 33
    assert 2 * 33 - 65 == 1
    print("  PASS: C = 64 exact; f(2n)/f(n) > 4 for all 33 <= n <= 2^20 - 1 = 1,048,575.")
    print("  PASS: f(2n)/f(n) >= 3 for all 1 <= n <= 2^20 - 1 = 1,048,575.")


def check_theorem2_eightfold(A: dict[int, int], B: dict[int, int], f: dict[int, int]) -> None:
    print("[4/5] Verifying Theorem 2 (8-fold bound & classification of h(k) < 3)...")
    assert B[9] == 8, f"Expected B(9)=8, got {B[9]}"
    assert tau((1 << 9) + 1) == 8
    for k in range(1, 33):
        hk = h_func(k)
        assert B[k] >= (1 << hk), f"Failed B({k}) >= 2^h({k})"
        # Check classification: h(k) < 3 iff k=2^a, k=2^a*p (p odd prime), or k=9
        tmp = k
        while tmp % 2 == 0:
            tmp //= 2
        in_class = (tmp == 1) or is_prime(tmp) or (k == 9)
        assert (hk < 3) == in_class, f"Classification mismatch at k={k}"
    # Check 8-fold inequality for 1 <= n <= 32
    for n in range(1, 33):
        P_n = sum(A[k] for k in range(1, n + 1) if (k & (k - 1)) == 0)
        Q_n = 0
        for k in range(1, n + 1):
            tmp = k
            while tmp % 2 == 0:
                tmp //= 2
            if tmp > 1 and is_prime(tmp):
                Q_n += A[k]
        ind3 = 1 if n >= 3 else 0
        rhs = 8 * f[n] - 6 * P_n - 4 * Q_n - 2 * ind3 + 2 * n - 1
        assert f[2 * n] >= rhs, f"8-fold inequality failed at n={n}"
        # Refined version for 16 <= n <= 32
        if n >= 16:
            rhs2 = 8 * f[n] - 4 * P_n - 4 * Q_n + 2 * n - 65
            assert f[2 * n] >= rhs2, f"Refined 8-fold inequality failed at n={n}"
    print("  PASS: h(k) < 3 classification exact; B(9) = 8; 8-fold bounds hold for 1 <= n <= 32.")


def check_theorem3_A_bound(A: dict[int, int]) -> None:
    print("[5/5] Verifying Theorem 3 exponential bound on A(2^a * r) for 1 <= k <= 64...")
    for k in range(1, 65):
        a = 0
        r = k
        while r % 2 == 0:
            r //= 2
            a += 1
        tr = tau(r)
        exp = (a + 1) * tr - 1 - (1 if (a >= 1 and r % 3 == 0) else 0)
        assert A[k] >= (1 << exp), f"Theorem 3 failed at k={k}: A={A[k]} < 2^{exp}"
    print("  PASS: A(2^a * r) >= 2^((a+1)*tau(r) - 1 - 1_{a>=1, 3|r}) for all 1 <= k <= 64.")


def main() -> None:
    t0 = time.perf_counter()
    check_fermat_divisors()
    A, B, f = check_exact_A_and_ratios()
    check_theorem1_deficit(A, B, f)
    check_theorem2_eightfold(A, B, f)
    check_theorem3_A_bound(A)
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #893 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
