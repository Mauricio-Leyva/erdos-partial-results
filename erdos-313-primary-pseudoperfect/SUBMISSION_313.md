# Submission Draft — Erdős #313

## Problem number
`313`

## What is this?
`A verified partial result (a case, a bound, an exact value)` *(Note: see prior-literature caveat below before submitting — most items are classical/subsumed and best framed as a pure Lean 4 verification + elementary coprime-to-6 bound.)*

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-313-primary-pseudoperfect
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos313.lean
```

## Write-up (gist)
```
Problem: Erdős #313 — are there infinitely many pairs (m, P) with m >= 2 and P a finite nonempty set of distinct primes such that sum_{p in P} 1/p = 1 - 1/m? (Primary pseudoperfect numbers, OEIS A054377; still open.)

Prior baseline (explicitly NOT re-claimed):
- Butske–Jaje–Mayernik (2000, Math. Comp. 69) classified all solutions with |P| <= 8 (all even, hence odd implies |P| >= 9).
- Sondow–MacMillan (2017) analyzed residues mod 288.
- Han Wang (arXiv:2605.21518, May 2026) constructed new 9- and 10-prime solutions (N_9, N_10).
- Arévalo (odd |P| >= 14) and Mavrotheris (Aug 2026, |P| = 0 mod 8 for odd solutions, hence odd |P| >= 16).

Self-contained elementary results & pure Lean 4 formalization:

1. Theorem 1 (Squarefree characterization): m = prod_{p in P} p.
2. Theorem 2 (Sylvester step & elementary |P| <= 4 classification):
   Unique solutions for |P| <= 4 are (2, {2}), (6, {2,3}), (42, {2,3,7}), and (1806, {2,3,7,43}) via 1/2 + 1/5 + 1/7 + 1/11 + 1/770 = 720/770 < 1 (forcing q = 3) and (r - 6)(s - 6) = 37 (prime).
3. Theorem 3 (Elementary odd & coprime-to-6 lower bounds):
   - Odd (2 not in P): |P| >= 9 and m >= 3,234,846,615 (all k = 1..8 checked).
   - Coprime to 6 (gcd(m, 6) = 1): |P| >= 27 (first 26 primes >= 5, 5..107, give sum + 1/prod ≈ 0.998439 < 1; combined with Mavrotheris 2026's |P| = 0 mod 8, forces |P| >= 32).

How to check: run `python verify_313.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, zero mathlib, 0 sorry, 0 native_decide). `lean/Erdos313.lean` proves `isPrime_sound`, verifies the first 6 A054377 terms INCLUDING primality & distinctness of all factors, the |P| = 4 algebra and 720/770 < 1 bound, all k = 1..8 odd bounds, and the exact k = 26 coprime-to-6 rational certificate (`coprime6_k26_lt_one`).
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) wrote PROOF.md, verify_313.py (pure Python stdlib, <0.1 s), and lean/Erdos313.lean (pure Lean 4, zero mathlib, 0 sorry/native_decide, with verified primality, |P|=4 algebra, k=1..8 odd bounds, and k=26 coprime-to-6 certificate), crediting BJM (2000), Wang (2026), and Mavrotheris (2026). I checked the Lean build.
```
