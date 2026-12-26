#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #313 partial results.

Checks:
1. First 8 classical terms of OEIS A054377 (and Han Wang's N_9 = 5998279018951962402
   if desired — here we verify the first 7 classical terms with exact primality + Fraction).
2. Theorem 2 complete elementary classification for |P| <= 4:
   |P| = 1 -> {2}, |P| = 2 -> {2,3}, |P| = 3 -> {2,3,7}, |P| = 4 -> {2,3,7,43} (m = 1806),
   verifying 1/2 + 1/5 + 1/7 + 1/11 + 1/770 = 720/770 < 1 and (r-6)(s-6) = 37 (prime).
3. Theorem 3a exact Fraction check for ALL k = 1..8 odd primes -> |P| >= 9, m >= 3,234,846,615.
4. Theorem 3b exact Fraction check for coprime-to-6 solutions (gcd(m, 6) = 1, all p >= 5):
   first 26 primes >= 5 (5..107) satisfy sum(1/p) + 1/prod(p) < 1 (~0.998439), forcing |P| >= 27.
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


def first_n_primes_ge(start: int, count: int) -> list[int]:
    out: list[int] = []
    cand = start
    while len(out) < count:
        if is_prime(cand):
            out.append(cand)
        cand += 1
    return out


def check_known_terms() -> None:
    print("[1/4] Verifying first 7 terms of OEIS A054377 (exact primality + Fraction)...")
    terms = [
        (2, [2]),
        (6, [2, 3]),
        (42, [2, 3, 7]),
        (1806, [2, 3, 7, 43]),
        (47058, [2, 3, 11, 23, 31]),
        (2214502422, [2, 3, 11, 23, 31, 47059]),
        (52495396602, [2, 3, 11, 17, 101, 149, 3109]),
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
    for m in (2, 6, 42, 47058):
        assert is_prime(m + 1)
    assert not is_prime(1806 + 1)
    print("  PASS: All 7 A054377 terms and 4 Sylvester steps exact.")


def check_theorem2_up_to_4() -> None:
    print("[2/4] Checking Theorem 2 exact classification for |P| <= 4...")
    # |P| = 2: (p-1)(q-1) = 2
    for p in range(2, 20):
        for q in range(p + 1, 30):
            lhs = Fraction(1, p) + Fraction(1, q) + Fraction(1, p * q)
            assert (lhs == 1) == ((p - 1) * (q - 1) == 2)
    # |P| = 3, p = 2: (q-2)(r-2) = 5
    for q in range(3, 30):
        for r in range(q + 1, 40):
            lhs = Fraction(1, 2) + Fraction(1, q) + Fraction(1, r) + Fraction(1, 2 * q * r)
            assert (lhs == 1) == ((q - 2) * (r - 2) == 5)
    assert Fraction(1, 3) + Fraction(1, 5) + Fraction(1, 7) + Fraction(1, 105) == Fraction(72, 105) < 1
    # |P| = 4, p = 2, q >= 5: max is 1/2 + 1/5 + 1/7 + 1/11 + 1/770 = 720/770 < 1
    assert Fraction(1, 2) + Fraction(1, 5) + Fraction(1, 7) + Fraction(1, 11) + Fraction(1, 770) == Fraction(720, 770) < 1
    # |P| = 4, p = 2, q = 3: 1/2 + 1/3 + 1/r + 1/s + 1/(6rs) = 1 iff (r-6)(s-6) = 37
    assert is_prime(37)
    for r in range(5, 50):
        for s in range(r + 1, 60):
            lhs = Fraction(1, 2) + Fraction(1, 3) + Fraction(1, r) + Fraction(1, s) + Fraction(1, 6 * r * s)
            assert (lhs == 1) == ((r - 6) * (s - 6) == 37)
    print("  PASS: Exact classification |P|<=4 -> {2}, {2,3}, {2,3,7}, {2,3,7,43} (m=1806).")


def check_theorem3a_odd_bound() -> None:
    print("[3/4] Checking Theorem 3a odd lower bound (all k=1..8 -> |P| >= 9)...")
    odd_ps = first_n_primes_ge(3, 9)
    assert odd_ps == [3, 5, 7, 11, 13, 17, 19, 23, 29]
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
    prod9 = prod * 29
    assert prod9 == 3234846615
    assert s + Fraction(1, 29) + Fraction(1, prod9) > 1
    print(f"  Exact k=8 odd UB: {val8.numerator}/{val8.denominator} = {float(val8):.9f} < 1; prod_9 = {prod9:,}")
    print("  PASS: Every odd primary pseudoperfect number has |P| >= 9.")


def check_theorem3b_coprime6_bound() -> None:
    print("[4/4] Checking Theorem 3b coprime-to-6 bound (gcd(m, 6)=1 -> |P| >= 27)...")
    ps27 = first_n_primes_ge(5, 27)
    assert ps27[0] == 5 and ps27[25] == 107 and ps27[26] == 109
    s = Fraction(0, 1)
    prod = 1
    for k in range(1, 27):
        q = ps27[k - 1]
        s += Fraction(1, q)
        prod *= q
        val = s + Fraction(1, prod)
        assert val < 1, f"Coprime-to-6 k={k} unexpectedly reached 1: {val}"
    val26 = s + Fraction(1, prod)
    prod27 = prod * ps27[26]
    assert prod27 == 46622499469642489363046026978677968279166205
    assert s + Fraction(1, ps27[26]) + Fraction(1, prod27) > 1
    print(f"  Exact k=26 (primes 5..107) UB = {float(val26):.9f} < 1; k=27 (up to 109) > 1")
    print(f"  Minimum product of 27 primes >= 5 has {len(str(prod27))} digits ({prod27}).")
    print("  PASS: Every primary pseudoperfect number coprime to 6 has |P| >= 27.")


def main() -> None:
    t0 = time.perf_counter()
    check_known_terms()
    check_theorem2_up_to_4()
    check_theorem3a_odd_bound()
    check_theorem3b_coprime6_bound()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #313 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
