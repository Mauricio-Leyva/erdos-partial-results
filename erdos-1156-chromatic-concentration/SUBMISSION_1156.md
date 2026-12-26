# Submission Draft — Erdős #1156

## Problem number
`1156`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-1156-chromatic-concentration
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos1156.lean
```

## Write-up (gist)
```
Problem: Erdős #1156 (Alon–Spencer [AlSp92]) — does there exist a constant C such that chi(G(n, 1/2)) is a.s. concentrated on at most C values (Part 1), and does there exist omega(n) -> inf such that no interval of length omega(n) has probability >= 1/2 (Part 2)? (Both parts remain open.)

Prior baseline (not re-claimed):
- Heckel–Riordan (JLMS 2023, Theorem 5): any sequence of intervals with P(chi in [s_n, t_n]) -> 1 has width > n^c for infinitely many n (every c < 1/2).
- erdosproblemaday.com/report/1156 computed exact labelled rows a_{n,k} = #{G on [n] : chi(G) = k} for n <= 7 (noting log-concavity for n <= 7), the n = 8 prefix (a_{8,1}, a_{8,2}, a_{8,3}), all-n formulas for a_{n,2} and a_{n,n-1} = n(2^{n-1}-1) - C(n,2), and the M = 1 unimodality bridge for Part 1.

New partial results extending /report/1156 (all unconditional):

1. Theorem 1 (Exact all-n closed-form formula for a_{n, n-2}):
   Via complete structural classification of {K_4, K_3+K_2, 3K_2}-free complements H = bar{G}, for every n >= 4:
   a_{n, n-2} = n(n-1)*4^{n-2} - n^2(n-1)*2^{n-2} + 12*C(n,5) + 7*C(n,3) + 2*C(n,2)
   (all 3^{n-2}, 3^{n-3}, and C(n,4) terms cancel identically).
   Matches /report/1156 for n = 4..7 (40, 582, 5042, 34139) and gives exact upper-tail counts for all n >= 8: e.g. a_{8,6} = 201,824, a_{8,7} = 988, a_{8,8} = 1; a_{9,7} = 1,098,876; a_{10,8} = 5,671,794.

2. Theorem 2 (All-n factor-of-4 upper-tail log-concavity):
   For every n >= 4, a_{n, n-1}^2 > 4 * a_{n, n-2} * a_{n, n}, with exact limit a_{n,n-1}^2 / (a_{n,n-2} * a_{n,n}) -> 4, extending /report/1156's finite n <= 7 log-concavity check to an unconditional all-n theorem at the upper tail.

3. Theorem 3 (General M-modal sliding-interval theorem):
   For any discrete weight function p partitioned into M unimodal blocks and any finite set S of size <= C, there exists a single consecutive interval I of length <= C with sum_{k in S} p(k) <= M * sum_{k in I} p(k).
   At M = 1 this gives a machine-checked Lean 4 proof of /report/1156's unimodality bridge; for general M it shows any fixed-window anti-concentration Q_n(C) < (1 - eps)/M rules out Part 1 under M-modality.

How to check: run `python verify_1156.py` (pure Python stdlib, < 0.1 s, including exhaustive SOS verification on all 32,768 graphs at n = 6) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, zero mathlib, 0 sorry, 0 native_decide). `lean/Erdos1156.lean` proves `a_n_n2_piece_sum_eq` (algebraic cancellation), exact values n = 4..10, `upper_tail_log_concave_factor4` (all n >= 4), `unimodal_sliding_interval`, and `m_modal_sliding_interval` end-to-end; the graph-theoretic bijection decomposing {K_4, K_3+K_2, 3K_2}-free complements into the 5 structural pieces is proved in PROOF.md and exhaustively verified for n = 4, 5, 6 in verify_1156.py.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1–3, audited /report/1156 and prior literature (Heckel–Riordan 2023), wrote PROOF.md, verify_1156.py (pure Python stdlib, <0.1 s), and lean/Erdos1156.lean (pure Lean 4, zero mathlib, 0 sorry/native_decide, proving factor-4 log-concavity and the M-modal sliding-interval theorem). I checked the Lean build.
```
