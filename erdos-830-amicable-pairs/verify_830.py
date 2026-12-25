#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #830 partial results.

Checks:
1. Theorem 1 (Euler generalized Thābit parity obstruction + Thābit mod 5, 7, 11, 13):
   - For every (m, n) with 1 <= m < n <= 40 and n - m even, f = 2^(n-m) + 1:
     * m, n both even => 3 | r = 2^(n+m)*f^2 - 1 (and r > 3)
     * m, n both odd  => 3 | p = 2^m*f - 1 (and p > 3).
   - For classical Thābit (f = 3), all n >= 3:
     * n == 1 (mod 4) => 5 | q (and q > 5)
     * n == 2 (mod 4) => 5 | p (and p > 5)
     * n == 0 (mod 3) => 7 | r (and r > 7)
     Hence at most 4/12 = 1/3 of all n >= 3 survive: n in {4, 7, 8, 11} (mod 12).
   - Including mod 11 (ord_2=10) and mod 13 (ord_2=12): exact CRT survivor count mod 60.
   - Verifies the classical Thābit amicable pairs at n = 2, 4, 7.
2. Theorem 2 (Opposite-parity amicable pairs):
   - sigma(m) is odd iff m = k^2 or m = 2*k^2 (checked for 1 <= m <= 3000).
   - For every odd square b = v^2 (v <= 99 odd),
     sigma(b) mod 4 == (1 + 2 * #{p == 1 mod 4 : v_p(b) == 2 mod 4}) mod 4.
3. Theorem 3 (Abundancy-product identity & prime-power b bounds):
   - Least distinct amicable pair is (220, 284) (checked exhaustively for a <= 220).
   - (I(a)-1)(I(b)-1) = 1 and I(a)+I(b) > 4 for 6 classical pairs.
   - Exact omega_min(q)/P_min(q) lower bounds when b = q^e is a prime power (q = 3, 5, 7).
"""

from fractions import Fraction
import math
import time


def sigma(n: int) -> int:
    s = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            s += d
            if d * d != n:
                s += n // d
        d += 1
    return s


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


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def check_euler_thabit_obstructions() -> None:
    print("[1/3] Verifying Euler mod-3 parity & Thābit mod-5/7/11/13 obstructions...")
    for m in range(1, 41):
        for n in range(m + 1, 41):
            if (n - m) % 2 == 0:
                f = (1 << (n - m)) + 1
                p = (1 << m) * f - 1
                r = (1 << (n + m)) * f * f - 1
                if m % 2 == 0:
                    assert r % 3 == 0 and r > 3, f"Failed even-even at m={m}, n={n}"
                else:
                    assert p % 3 == 0 and p > 3, f"Failed odd-odd at m={m}, n={n}"

    # Classical Thābit rule (n = m + 1, f = 3)
    for n in range(3, 65):
        p = 3 * (1 << (n - 1)) - 1
        q = 3 * (1 << n) - 1
        r = 9 * (1 << (2 * n - 1)) - 1
        if n % 4 == 1:
            assert q % 5 == 0 and q > 5
        if n % 4 == 2:
            assert p % 5 == 0 and p > 5
        if n % 3 == 0:
            assert r % 7 == 0 and r > 7
        if n % 10 == 2:
            assert q % 11 == 0 and q > 11
        if n % 10 == 3:
            assert p % 11 == 0 and (n == 3 or p > 11)
        if n % 12 == 8:
            assert q % 13 == 0 and q > 13
        if n % 12 == 9:
            assert p % 13 == 0 and p > 13

    # Exact survivor classes mod 12 (from primes 5, 7)
    surv12 = [rem for rem in range(12) if rem % 4 in (0, 3) and rem % 3 in (1, 2)]
    assert surv12 == [4, 7, 8, 11], f"Unexpected surv12: {surv12}"

    # Exact survivor classes mod 60 (from primes 5, 7, 11, 13)
    surv60 = [
        rem for rem in range(60)
        if rem % 4 in (0, 3)
        and rem % 3 in (1, 2)
        and rem % 10 not in (2, 3)
        and rem % 12 not in (8, 9)
    ]
    assert len(surv60) == 12, f"Expected 12/60 survivors, got {len(surv60)}: {surv60}"

    # Verify classical Thābit amicable pairs at n = 2, 4, 7
    for n, expected in [(2, (220, 284)), (4, (17296, 18416)), (7, (9363584, 9437056))]:
        p = 3 * (1 << (n - 1)) - 1
        q = 3 * (1 << n) - 1
        r = 9 * (1 << (2 * n - 1)) - 1
        assert is_prime(p) and is_prime(q) and is_prime(r)
        a = (1 << n) * p * q
        b = (1 << n) * r
        assert (a, b) == expected
        sig_a = ((1 << (n + 1)) - 1) * (p + 1) * (q + 1)
        sig_b = ((1 << (n + 1)) - 1) * (r + 1)
        assert sig_a == a + b and sig_b == a + b
        if n >= 3:
            assert n % 60 in surv60
    print(f"  PASS: Euler mod-3 parity exact; Thābit surv12={surv12} (4/12=1/3), surv60={len(surv60)}/60 (1/5).")


def check_opposite_parity_structure() -> None:
    print("[2/3] Verifying opposite-parity sigma(m) odd & mod-4 congruence...")
    for m in range(1, 3001):
        s = sigma(m)
        is_sq_or_2sq = (math.isqrt(m) ** 2 == m) or (m % 2 == 0 and math.isqrt(m // 2) ** 2 == m // 2)
        assert (s % 2 == 1) == is_sq_or_2sq, f"Mismatch at m={m}"

    for v in range(1, 101, 2):
        b = v * v
        sb = sigma(b)
        fac = factorize(b)
        cnt = sum(1 for p, e in fac.items() if p % 4 == 1 and e % 4 == 2)
        assert sb % 4 == (1 + 2 * (cnt % 2)) % 4, f"Mod-4 mismatch at b={b}"
        # For any even a with sigma(a) = sb, a = sb - b == 2*(cnt%2) (mod 4)
        assert (sb - b) % 4 == 2 * (cnt % 2)
    print("  PASS: sigma(m) odd iff m in {k^2, 2k^2} (m<=3000); sigma(v^2) mod 4 verified (v<=99).")


def check_abundancy_identity_and_bounds() -> None:
    print("[3/3] Verifying abundancy identity (I(a)-1)(I(b)-1)=1, min pair, and prime-power b bounds...")
    found = []
    for a in range(1, 221):
        sa = sigma(a)
        b = sa - a
        if b > a and sigma(b) == sa:
            found.append((a, b))
    assert found == [(220, 284)], f"Unexpected small pairs: {found}"

    pairs = [
        (220, 284),
        (1184, 1210),
        (2620, 2924),
        (5020, 5564),
        (6232, 6368),
        (17296, 18416),
    ]
    for a, b in pairs:
        sa = sigma(a)
        sb = sigma(b)
        assert sa == a + b and sb == a + b
        Ia = Fraction(sa, a)
        Ib = Fraction(sb, b)
        assert Ia > 2 and Ib < 2
        assert (Ia - 1) * (Ib - 1) == 1
        assert Ia + Ib > 4
        assert Ia * Ib == Ia + Ib

    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    for q, expected_w, expected_P in [(3, 3, 5), (5, 6, 13), (7, 14, 43)]:
        prod = Fraction(1, 1)
        i = 0
        while prod <= q:
            p = primes[i]
            prod *= Fraction(p, p - 1)
            i += 1
        assert i == expected_w and primes[i - 1] == expected_P
    print("  PASS: Least distinct pair (220,284); identity (I(a)-1)(I(b)-1)=1 & prime-power b bounds verified.")


def main() -> None:
    t0 = time.perf_counter()
    check_euler_thabit_obstructions()
    check_opposite_parity_structure()
    check_abundancy_identity_and_bounds()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #830 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
