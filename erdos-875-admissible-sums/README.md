# Erdős #875 — Exact Chain Inequality, Quadratic Growth Barrier, and Infinite-vs-Finite Constant Separation

> **Public review (`VERIFIED`, 2026-12-27):** https://erdosproblemaday.com/submission/mhkgxe  
> *Note:* Deshouillers–Freiman's (1999) sharp finite bound holds for sufficiently large $N$; check Erdős–Nicolas–Sárközy (1991) before presenting the $\limsup$ deduction as novel.

Partial result on [Erdős Problem #875](https://erdosproblemaday.com/problem/875):

> Let $A = \{a_1 < a_2 < \cdots\} \subset \mathbb{N}$ be an infinite set whose $r$-fold distinct subset-sum sets $S_r$ ($r \ge 1$) are pairwise disjoint (*admissible*). How slowly can $A$ grow?

The problem remains **open**. Building beyond the finite extremal bound $|A \cap [1, N]| \le (2 + o(1))\sqrt{N}$ of Straus (1966) and Deshouillers–Freiman (1999) (sharp for finite sets), we prove and formalize end-to-end in pure Lean 4:

1. **Theorem 1 (Exact finite chain inequality, Lean-formalized from admissibility):** For every admissible set $\{a_1 < \cdots < a_n\} \subset \mathbb{N}_{>0}$ and all $1 \le k \le n$,
   $$\frac{k\bigl(3n(k+1) - (k+1)(2k+1) + 6\bigr)}{6} \le \sum_{i=n-k+1}^{n} a_i - a_1 + 1.$$
2. **Theorem 2 (Exact cubic sum bound & infinite-vs-finite separation):** Setting $k = n$ gives $\sum_{i=1}^{n} a_i \ge \frac{n^3 + 5n}{6} + a_1 - 1$, forcing for every **infinite** admissible set
   $$\limsup_{n \to \infty} \frac{a_n}{n^2} \ge \frac{1}{2}, \qquad \liminf_{x \to \infty} \frac{A(x)}{\sqrt{x}} \le \sqrt{2} \approx 1.41421 < 2,$$
   strictly separating infinite admissible sets from the finite Deshouillers–Freiman constant $2$ (and ruling out $a_{n+1} - a_n \le (1-\varepsilon)n$).
3. **Theorem 3 (Zero-error recovery of Straus's quadratic bound, Lean-formalized):** $16\, a_n \ge 3 n^2$ for every $n \ge 1$, hence $A(x) \le \frac{4}{\sqrt{3}}\sqrt{x}$ for all $x \ge 1$.

## Files

- [`PROOF.md`](PROOF.md) — full proofs, literature context, and exact status labels.
- [`verify_875.py`](verify_875.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos875.lean`](../lean/Erdos875.lean) — pure Lean 4 (`v4.37.1`, zero mathlib, `0 sorry`, `0 native_decide`) end-to-end formalization of Theorems 1, 2 (finite part), and 3 directly from `Admissible`.
- [`SUBMISSION_875.md`](SUBMISSION_875.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_875.py
cd ../lean && lake build
```
