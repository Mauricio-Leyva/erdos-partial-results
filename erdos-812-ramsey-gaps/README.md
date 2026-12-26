# Erdős #812 — Double-Transfer Lemma & Tightened Ratio Bounds

> **Public review (`VERIFIED`, 2026-12-26):** https://erdosproblemaday.com/submission/7tjyfu

Partial result on [Erdős Problem #812](https://erdosproblemaday.com/problem/812):

> Does $R(n+1)/R(n) \ge 1 + c$ hold for all sufficiently large $n$? Does $R(n+1) - R(n) \gg n^2$?

Both questions remain **open**. Building on `erdosproblemaday.com/report/812`, we prove three self-contained partial results:

1. **Theorem 1 (Exact double-transfer lemma, factor-of-2 strengthening):** For all $n \ge 2$ and $h \ge 1$,
   $$R(n+h) - R(n) \ge r(h+1, n) + r(h+1, n+h) - 2.$$
   This doubles the leading constant of `report/812`'s transfer lemma $R(n+h) - R(n) \ge r(h+1, n+h) - 1$ for every fixed $h \ge 1$ (e.g. improving the HHKP `h = 2` bound from $(\tfrac{1}{2}+o(1))n^2/\log n$ to $(1+o(1))n^2/\log n$). Explicit witness graphs are brute-force verified for $(n,h)=(2,1), (3,1), (3,2)$.
2. **Lemma 2 (Supermultiplicativity via blow-up):** $f(ab) \ge f(a)f(b)$ for $f(m) = R(m+1) - 1$, verified explicitly on $C_5[C_5]$ ($25$ vertices, $(5,5)$-free).
3. **Theorem 3 (Tightened waiting intervals for $q_n = R(n+1)/R(n)$):** Every $[x, Lx)$ ($L \ge 5$, $x \ge 2$) contains $j$ with $q_j > 2^{(L-4)/(2L-2)}$ — giving $q_j > 1.09$ on $[x, 5x)$ and $q_j > 1.148$ on $[x, 6x)$ (vs $1.1$ in `report/812`).

## Files

- [`PROOF.md`](PROOF.md) — full proofs and status labels.
- [`verify_812.py`](verify_812.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`SUBMISSION_812.md`](SUBMISSION_812.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_812.py
```
