# Submission Draft — Erdős #830

## Problem number
`830`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-830-amicable-pairs
```

## Write-up (gist)
```
Problem: Erdős #830 — are there infinitely many amicable pairs (a, b) with sigma(a) = sigma(b) = a + b? (Still open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/830 verified A(10^8) = 236 (231 distinct pairs + 5 perfect diagonals), gave an aliquot-cycle reduction, and diagnosed the Thābit simultaneous-primality wall.

New partial results (label: PARTIAL, all unconditional elementary-rigorous):

1. Theorem 1 (Euler–Thābit modular obstructions):
   - In Euler's generalized rule (1 <= m < n, f = 2^{n-m} + 1), m and n MUST have opposite parity: if both are even then 3 | r (r >= 1599); if both are odd then 3 | p (p >= 9).
   - In the classical Thābit rule (f = 3), for all n >= 3, primes 5 and 7 leave only 4/12 = 1/3 of exponents (n == 4, 7, 8, 11 mod 12), and primes 5, 7, 11, 13 leave only 12/60 = 1/5 of exponents mod 60.

2. Theorem 2 (Opposite-parity structure):
   If (a, b) is amicable with a even and b odd, then a in {k^2, 2k^2}, b = v^2, and sigma(a) = sigma(b) == 1 + 2*N_1(b) (mod 4), where N_1(b) = #{p == 1 mod 4 : v_p(b) == 2 mod 4}. Thus 4 | a iff N_1(b) is even.

3. Theorem 3 (Abundancy-product identity & prime-power b bounds):
   For every distinct pair (a < b), (I(a)-1)(I(b)-1) = 1 and I(a)+I(b) = I(a)I(b) > 4. If b = q^e (q odd prime), then I(a) > q, forcing omega(a) >= omega_min(q) and P^+(a) >= P_min(q) (e.g. q=3 => omega>=3, P^+>=5; q=5 => omega>=6, P^+>=13; q=7 => omega>=14, P^+>=43).

How to check: run `python verify_830.py` (pure Python stdlib, < 0.1 s). It checks Euler's mod-3 parity obstruction for all m < n <= 40, Thābit mod-5/7/11/13 obstructions for n <= 64 and exact survivor counts mod 12 and mod 60, the classical pairs at n=2,4,7, the sigma-odd and mod-4 identities, least pair (220,284), and Theorem 3.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1-3 and wrote PROOF.md and verify_830.py (pure Python stdlib, < 0.1 s), building on the context of report/830. A separate blind referee subagent audited all three proofs (catching the exact mod-5/7 residue classes in Theorem 1) and reran verify_830.py.
```
