#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #313 partial results.

Checks:
1. First 6 primary pseudoperfect numbers (OEIS A054377):
   2, 6, 42, 1806, 47058, 2214502422 — verifying exact primality of each factor,
   m = prod(P), and sum(1/p for p in P) == 1 - 1/m (exact Fraction arithmetic).
2. Sylvester step on m = 2, 6, 42, 47058 (where m+1 = 3, 7, 43, 47059 are prime).
3. Theorem 2 complete classification for |P| <= 3 (all triples up to small bound +
   exact algebraic identities (p-1)(q-1)=2 and (q-2)(r-2)=5).
4. Theorem 3 exact Fraction proof that every odd solution has |P| >= 9 and
   m >= 3*5*7*11*13*17*19*23*29 = 3,234,846,615.
"""

from fractions import Fraction
import time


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


def check_first_six_terms() -> None:
    print("[1/3] Verifying first 6 terms of OEIS A054377 (exact Fraction)...")
    terms = [
        (2, [2]),
        (6, [2, 3]),
        (42, [2, 3, 7]),
        (1806, [2, 3, 7, 43]),
        (47058, [2, 3, 11, 23, 31]),
        (2214502422, [2, 3, 11, 23, 31, 47059]),
    ]
    for m, ps in terms:
        assert len(ps) == len(set(ps))
        prod = 1
        for p in ps:
            assert is_prime(p), f"{p} is not prime!"
            prod *= p
        assert prod == m, f"prod={prod} != m={m}"
        s = sum(Fraction(1, p) for p in ps)
        assert s == 1 - Fraction(1, m), f"sum mismatch at m={m}"
    # Check Sylvester steps
    for m in (2, 6, 42, 47058):
        assert is_prime(m + 1)
    assert not is_prime(1806 + 1)
    print("  PASS: All 6 A054377 terms and 4 Sylvester steps exact.")


def check_theorem2_identities() -> None:
    print("[2/3] Checking Theorem 2 classification identities for |P| <= 3...")
    # |P| = 2: 1/p + 1/q + 1/(pq) = 1 iff (p-1)(q-1) = 2
    for p in range(2, 20):
        for q in range(p + 1, 30):
            lhs = Fraction(1, p) + Fraction(1, q) + Fraction(1, p * q)
            assert (lhs == 1) == ((p - 1) * (q - 1) == 2)
    # |P| = 3, p = 2: 1/2 + 1/q + 1/r + 1/(2qr) = 1 iff (q-2)(r-2) = 5
    for q in range(3, 30):
        for r in range(q + 1, 40):
            lhs = Fraction(1, 2) + Fraction(1, q) + Fraction(1, r) + Fraction(1, 2 * q * r)
            assert (lhs == 1) == ((q - 2) * (r - 2) == 5)
    # |P| = 3, p >= 3: max is 1/3 + 1/5 + 1/7 + 1/105 = 72/105 < 1
    assert Fraction(1, 3) + Fraction(1, 5) + Fraction(1, 7) + Fraction(1, 105) == Fraction(72, 105) < 1
    print("  PASS: Exact classification |P|=1 -> {2}, |P|=2 -> {2,3}, |P|=3 -> {2,3,7}.")


def check_theorem3_odd_bound() -> None:
    print("[3/3] Checking Theorem 3 odd lower bound (|P| >= 9, exact Fraction)...")
    odd_ps = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    s = Fraction(0, 1)
    prod = 1
    for k in range(1, 9):
        q = odd_ps[k - 1]
        s += Fraction(1, q)
        prod *= q
        val = s + Fraction(1, prod)
        assert val < 1, f"Odd k={k} unexpectedly reached 1: {val}"
    assert prod == 111546435
    val8 = s + Fraction(1, prod)
    assert val8 == Fraction(15918569, 15935205)
    print(f"  Exact k=8 odd upper bound: {val8.numerator}/{val8.denominator} = {float(val8):.9f} < 1")
    prod9 = prod * 29
    assert prod9 == 3234846615
    print(f"  Exact prod of first 9 odd primes = {prod9:,}")
    # Also check k=9 reaches >= 1
    assert s + Fraction(1, 29) + Fraction(1, prod9) > 1
    print("  PASS: Every odd primary pseudoperfect number has |P| >= 9.")


def main() -> None:
    t0 = time.perf_counter()
    check_first_six_terms()
    check_theorem2_identities()
    check_theorem3_odd_bound()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #313 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
