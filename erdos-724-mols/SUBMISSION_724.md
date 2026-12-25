# Submission Draft — Erdős #724

## Problem number
`724`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-724-mols
```

## Write-up (gist)
```
Problem: Erdős #724 — is f(n), the maximum number of mutually orthogonal Latin squares of order n, at least c * sqrt(n) for all large n? (Still open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/724 noted Lu (1985) f(n) >= n^{10/143} - 2, verified the (108, 10, 1) difference matrix (f(108) >= 9), and ruled out an 11th row in its 3^2-equivariant family.

New partial results (label: PARTIAL):

1. Theorem 1 (unconditional elementary, proving the classical Hall–Paige/Jungnickel obstruction from scratch):
   For any finite abelian group G of order n, s(G) = sum_{g in G} g equals 0 iff n is odd or the Sylow 2-subgroup of G is non-cyclic; otherwise s(G) = t (unique involution). Consequently, no abelian group with nontrivial cyclic Sylow 2-subgroup (in particular every order n == 2 mod 4) admits an (n, k, 1)-difference matrix for any k >= 3. Sharpness: explicit (12, 3, 1)-DM and 2 MOLS(12) over Z_2^2 x Z_3 constructed from GF(4) x GF(3).

2. Theorem 2 (unconditional elementary):
   For every n >= 4, the MacNeish bound M(n) = min_{p^a || n} (p^a - 1) satisfies M(n) >= sqrt(n) iff n is a prime power; otherwise M(n) < sqrt(n) - 1.

3. Theorem 3 (modulo Bruck–Ryser 1949 and d=1 completion; d=2 Shrikhande 1961 for n > 4):
   Every n > 4 with n == 1 or 2 (mod 4) that is not a sum of two squares satisfies f(n) <= n - 3 (and in fact f(n) <= n - 4 via Shrikhande's d=2 completion of n-3 MOLS; 20 orders in (4, 100] certified).

How to check: run `python verify_724.py` (pure Python stdlib, < 0.1 s). It verifies s(G) across 14 abelian groups, exhaustively rules out orthomorphisms in Z_2, Z_4, Z_6, checks the (12,3,1)-DM and resulting 2 MOLS(12), verifies Theorem 2 for all 4 <= n <= 5000 with exact integer squares, and cross-checks all 20 non-plane orders <= 100.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) wrote PROOF.md and verify_724.py (pure Python stdlib, < 0.1 s), proving Theorems 1-2 from scratch and assembling Theorem 3 from Bruck–Ryser (1949) and Shrikhande (1961). A separate blind referee subagent audited every proof and reran verify_724.py.
```
