# Erdős #1156 — Exact $(n-2)$-Chromatic Formula, All-$n$ Upper-Tail Log-Concavity, and $M$-Modal Concentration Bridge

> **Public review (`VERIFIED`, 2026-12-27):** https://erdosproblemaday.com/submission/68zv85  
> *Note:* `lean/Erdos1156.lean` covers the algebra and inequalities, not the graph-theoretic classification (which is proved in `PROOF.md`, checked exhaustively in `verify_1156.py` for $n \le 6$, and confirmed at $n = 8$, $a_{8,6} = 201{,}824$, by the reviewer's enumeration).

Partial results on [Erdős Problem #1156](https://erdosproblemaday.com/problem/1156):

> Does there exist a constant $C$ such that $\chi(G(n, 1/2))$ is almost surely concentrated on at most $C$ values?

Both parts of the problem remain **open**. Extending `erdosproblemaday.com/report/1156` (which proved all-$n$ formulas for $a_{n,2}, a_{n,n-1}$, verified log-concavity for $n \le 7$, computed the $n = 8$ prefix through $a_{8,3}$, and gave a unimodality bridge for Part 1), we prove:

1. **Theorem 1 (Exact all-$n$ formula for $a_{n, n-2}$):** For every $n \ge 4$,
   $$a_{n, n-2} = n(n - 1) 4^{n - 2} - n^2(n - 1) 2^{n - 2} + 12\binom{n}{5} + 7\binom{n}{3} + 2\binom{n}{2}$$
   The sequence $a_{n,n-2}$ is listed as [OEIS A402111](https://oeis.org/A402111). It starts at $n=3$ with $a_{3,1}=1$, since only the edgeless graph has chromatic number 1.
   For example, $a_{8,6} = 201{,}824$, $a_{9,7} = 1{,}098{,}876$, and $a_{10,8} = 5{,}671{,}794$.
2. **Theorem 2 (All-$n$ factor-of-4 upper-tail log-concavity, Lean-formalized):** For every $n \ge 4$,
   $$a_{n, n-1}^2 > 4\, a_{n, n-2}\, a_{n, n} \qquad \text{with} \qquad \lim_{n \to \infty} \frac{a_{n, n-1}^2}{a_{n, n-2}\, a_{n, n}} = 4.$$
3. **Theorem 3 (General $M$-modal sliding-interval theorem, Lean-formalized):** Any discrete weight function $p$ partitioned into $M$ unimodal blocks satisfies $\sum_{k \in S} p(k) \le M \sum_{k \in I} p(k)$ for some single consecutive interval $I$ of length $|I| \le |S|$ (formalizing the $M = 1$ unimodality bridge in Lean 4 and extending it to arbitrary $M$-modal distributions).

## Files

- [`PROOF.md`](PROOF.md) — full proofs, exact tables, and prior baseline attribution.
- [`verify_1156.py`](verify_1156.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`, including exhaustive $n = 4, 5, 6$ SOS verification).
- [`../lean/Erdos1156.lean`](../lean/Erdos1156.lean) — pure Lean 4 (`v4.37.1`, zero mathlib, `0 sorry`, `0 native_decide`) proving `a_n_n2_piece_sum_eq`, `upper_tail_log_concave_factor4`, `unimodal_sliding_interval`, and `m_modal_sliding_interval`.
- [`SUBMISSION_1156.md`](SUBMISSION_1156.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_1156.py
cd ../lean && lake build
```
