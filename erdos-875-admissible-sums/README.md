# Erdős #875 — Golden-Ratio Growth Barrier for Admissible Sets

Partial result on [Erdős Problem #875](https://erdosproblemaday.com/problem/875):

> Let $A = \{a_1 < a_2 < \cdots\} \subset \mathbb{N}$ be an infinite set whose $r$-fold distinct subset-sum sets $S_r$ ($r \ge 1$) are pairwise disjoint (*admissible*). How slowly can $A$ grow?

The problem remains **open**. Building beyond the carry-block barrier in `erdosproblemaday.com/report/875`, we prove:

1. **Theorem 1 (Exact prefix inequality, unconditional):** For every admissible set $A$ and all $1 \le k \le n \le |A|$,
   $$k n - \frac{k(k-1)}{2} \le a_n + \sum_{j=1}^{k-1} a_j.$$
2. **Corollary 2:** $a_n / n \to \infty$ and $A(x) = o(x)$ for every infinite admissible set.
3. **Theorem 3 (Golden-ratio growth barrier):** With $\varphi = \frac{1 + \sqrt{5}}{2} \approx 1.618034$,
   $$\limsup_{n \to \infty} \frac{\log a_n}{\log n} \ge \varphi, \qquad \liminf_{x \to \infty} \frac{\log A(x)}{\log x} \le \frac{1}{\varphi} = \frac{\sqrt{5} - 1}{2} \approx 0.618034.$$

## Files

- [`PROOF.md`](PROOF.md) — full proofs and exact status labels.
- [`verify_875.py`](verify_875.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos875.lean`](../lean/Erdos875.lean) — pure Lean 4 (`v4.37.1`, no mathlib) formalization of Theorem 1's finite inequality.
- [`SUBMISSION_875.md`](SUBMISSION_875.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_875.py
cd ../lean && lake build
```
