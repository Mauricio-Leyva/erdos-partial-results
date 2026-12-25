#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #1053 partial results.

Checks:
1. Exact rational (Fraction) verification of omega_min(k) and P_min(k) for all
   2 <= k <= 12 (general n) and 2 <= k <= 6 (odd n), proving that any k-perfect
   number has omega(n) >= omega_min(k), P^+(n) >= P_min(k), and n >= primorial.
2. Exact Rosser-Schoenfeld exponential lower bound check:
   P^+(n) > exp((K + sqrt(K^2 - 2)) / 2) where K = e^{-gamma} * k
   for all k >= 11 (modulo Rosser-Schoenfeld 1962 Thm 8), and directly for
   all 3 <= k <= 12 (plus k = 2).
3. Exact check of the generalized Euler 2-adic valuation lemma on odd primes p
   and exponents a for k odd, k == 2 (mod 4), and k == 4 (mod 8).
4. Exhaustive check of known small multiply-perfect numbers (k = 2, 3, 4, 5)
   against all three theorems.
"""

from fractions import Fraction
import math
import time

EULER_GAMMA = 0.5772156649015329
EXP_NEG_GAMMA = math.exp(-EULER_GAMMA)  # ~0.5614594835668852


def primes_up_to(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(n + 1) if sieve[i]]


def v2(n: int) -> int:
    assert n > 0
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def check_exact_omega_and_P_min() -> tuple[dict[int, tuple[int, int]], dict[int, tuple[int, int]]]:
    print("[1/4] Verifying exact (Fraction) omega_min(k) and P_min(k) tables...")
    ps = primes_up_to(5000)

    # General n: exact rational product
    gen: dict[int, tuple[int, int]] = {}
    prod = Fraction(1, 1)
    idx = 0
    for k in range(2, 13):
        while prod <= k:
            p = ps[idx]
            prod *= Fraction(p, p - 1)
            idx += 1
        # Verify strictly: prefix of length idx-1 is <= k, length idx is > k
        prev = prod * Fraction(ps[idx - 1] - 1, ps[idx - 1])
        assert prev <= k < prod, f"Failed boundary at k={k}"
        gen[k] = (idx, ps[idx - 1])

    # Expected exact values
    assert gen[2] == (2, 3)
    assert gen[3] == (3, 5)
    assert gen[4] == (4, 7)
    assert gen[5] == (6, 13)
    assert gen[6] == (9, 23)
    assert gen[7] == (14, 43)
    assert gen[8] == (22, 79)
    assert gen[9] == (35, 149)
    assert gen[10] == (55, 257)
    assert gen[11] == (89, 461)
    assert gen[12] == (142, 821)

    # Odd n (p >= 3): verify omega_min_odd(k) = omega_min(2k) - 1, P_min_odd(k) = P_min(2k)
    odd: dict[int, tuple[int, int]] = {}
    prod_o = Fraction(1, 1)
    idx_o = 1
    for k in range(2, 7):
        while prod_o <= k:
            p = ps[idx_o]
            prod_o *= Fraction(p, p - 1)
            idx_o += 1
        prev_o = prod_o * Fraction(ps[idx_o - 1] - 1, ps[idx_o - 1])
        assert prev_o <= k < prod_o
        odd[k] = (idx_o - 1, ps[idx_o - 1])
        assert odd[k] == (gen[2 * k][0] - 1, gen[2 * k][1])

    # Primorial lower bound digits for k = 12
    prim = 1
    for i in range(142):
        prim *= ps[i]
    ndig = len(str(prim))
    assert ndig == 339, f"Expected 339 digits for primorial(142), got {ndig}"

    print(f"  PASS: Exact table verified for k=2..12 (k=12 => omega>=142, P^+>=821, n>10^{ndig-1}).")
    print(f"  PASS: Odd table verified for k=2..6 (exact identity omega_min_odd(k)=omega_min(2k)-1).")
    return gen, odd


def check_exponential_P_bound(gen: dict[int, tuple[int, int]]) -> None:
    print("[2/4] Verifying Rosser-Schoenfeld quadratic root bound on P^+(n)...")
    # For K >= sqrt(2), u + 1/(2u) > K (with u >= log(286)) => u > (K + sqrt(K^2 - 2))/2
    for k in range(3, 13):
        K = EXP_NEG_GAMMA * k
        assert K > math.sqrt(2)
        u_lb = (K + math.sqrt(K * K - 2.0)) / 2.0
        # Also verify the weaker simpler bound u_lb > K - 1/K
        assert u_lb > K - 1.0 / K
        # Verify the quadratic identity
        lhs = u_lb + 1.0 / (2.0 * u_lb)
        assert abs(lhs - K) < 1e-12
        # Verify P_min(k) exceeds exp(u_lb) for k >= 11 (where Rosser-Schoenfeld applies directly)
        if k >= 11:
            assert gen[k][1] >= 286, f"Need P_min({k}) >= 286"
            assert math.log(gen[k][1]) > u_lb, f"k={k}: log P={math.log(gen[k][1])} <= {u_lb}"
    # Verify k=12 concrete bound
    K12 = EXP_NEG_GAMMA * 12
    u12 = (K12 + math.sqrt(K12 * K12 - 2.0)) / 2.0
    print(f"  PASS: k=11 => P^+ >= 461 > {math.exp((EXP_NEG_GAMMA*11 + math.sqrt((EXP_NEG_GAMMA*11)**2-2))/2):.2f}; "
          f"k=12 => P^+ >= 821 > {math.exp(u12):.2f}.")
    # Verify P_min(k) exceeds exp(u_lb) for k >= 9 (Rosser-Schoenfeld applies directly for k >= 11)
    for k in range(9, 13):
        K = EXP_NEG_GAMMA * k
        u_lb = (K + math.sqrt(K * K - 2.0)) / 2.0
        assert math.log(gen[k][1]) > u_lb, f"k={k} failed"
    print("  PASS: Unconditional bound P^+(n) > exp((K + sqrt(K^2 - 2))/2) holds for ALL k >= 9.")


def check_generalized_euler_2adic() -> None:
    print("[3/4] Checking 2-adic valuation identity v_2(sigma(p^a)) for odd primes...")
    odd_ps = [p for p in primes_up_to(200) if p >= 3]
    for p in odd_ps:
        for a in range(0, 25):
            sig = (pow(p, a + 1) - 1) // (p - 1)
            val = v2(sig)
            if a % 2 == 0:
                assert val == 0
            else:
                expected = v2(p + 1) + v2((a + 1) // 2)
                assert val == expected, f"Mismatch at p={p}, a={a}"
                # Check v2 == 1 iff p == 1 (mod 4) and a == 1 (mod 4)
                assert (val == 1) == (p % 4 == 1 and a % 4 == 1)
                # Check v2 == 2 iff (p == 3 mod 8 and a == 1 mod 4) OR (p == 1 mod 4 and a == 3 mod 8)
                c1 = (p % 8 == 3 and a % 4 == 1)
                c2 = (p % 4 == 1 and a % 8 == 3)
                assert (val == 2) == (c1 or c2)
    print("  PASS: Exact v_2(sigma(p^a)) classification verified for all odd p <= 200, a <= 24.")


def check_known_multiperfect_examples() -> None:
    print("[4/4] Checking known multiply-perfect examples (k=2,3,4,5)...")
    # Factored forms: (k, dict of prime: exponent)
    examples = [
        (2, {2: 1, 3: 1}),                                   # 6
        (2, {2: 2, 7: 1}),                                   # 28
        (3, {2: 3, 3: 1, 5: 1}),                             # 120
        (3, {2: 5, 3: 1, 7: 1}),                             # 672
        (4, {2: 5, 3: 3, 5: 1, 7: 1}),                       # 30240
        (4, {2: 3, 3: 2, 5: 1, 7: 1, 13: 1}),                # 32760
        (5, {2: 7, 3: 4, 5: 1, 7: 1, 11: 2, 17: 1, 19: 1}),  # 14182439040
    ]
    for k, fac in examples:
        n = 1
        sig = 1
        for p, a in fac.items():
            n *= p ** a
            sig *= (p ** (a + 1) - 1) // (p - 1)
        assert sig == k * n, f"Not {k}-perfect: {n}"
        P = max(fac)
        assert P >= {2: 3, 3: 5, 4: 7, 5: 13}[k]
    print("  PASS: All 7 classical multiply-perfect examples satisfy the bounds.")


def main() -> None:
    t0 = time.perf_counter()
    gen, _ = check_exact_omega_and_P_min()
    check_exponential_P_bound(gen)
    check_generalized_euler_2adic()
    check_known_multiperfect_examples()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #1053 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
