# Erdős #345 — Prime-Power $\{0, 1\}$-Modulus Obstructions and Anti-Mean Modular Counting Lower Bounds for $T(n^k)$

> **Public review (`VERIFIED`, 2026-12-27):** https://erdosproblemaday.com/submission/mmk6i4  
> *Note:* Lower bounds alone cannot show $T(n^k) > T(n^{k+1})$; moving on the question itself would also require matching upper bounds on $T(n^k)$.

Partial results on [Erdős Problem #345](https://erdosproblemaday.com/problem/345) (OEIS [A001661](https://oeis.org/A001661)):

> Let $T(n^k)$ be the threshold of completeness of the positive $k$-th powers $\{1^k, 2^k, 3^k, \dots\}$. Are there infinitely many $k$ such that $T(n^k) > T(n^{k+1})$?

The problem remains **open** (`0` prior submissions on `erdosproblemaday.com`). We prove three unconditional lower-bound theorems (all **formalized end-to-end directly from `IsThreshold` in pure Lean 4**) that quantitatively establish the Erdős–Graham $2^t$ residue-inflation mechanism:

1. **Theorem 1 (Universal counting lower bound, Lean-formalized):** $T(n^k) \ge (m + 1)^k - 2^m + 1$ for every $k, m \ge 1$.
2. **Theorem 2 (Exact prime-power $\{0, 1\}$-modulus obstruction, Lean-formalized):** Whenever $(p, q)$ satisfies $x^k \equiv 0 \pmod q$ ($p \mid x$) and $x^k \equiv 1 \pmod q$ ($p \nmid x$) — in particular $(2, 4k)$ for every $k = 2^t$ ($t \ge 2$) — we have $T(n^k) \ge \sum_{j=1}^{q-1} u_j^k - q + 1$ (giving $T(n^4) \ge 2{,}420{,}992$ and $T(n^8) \ge 7.497 \times 10^{14}$, $70\text{–}100\times$ above plain counting).
3. **Theorem 3 (Anti-mean modular counting bound, Lean-formalized):** For every $m \ge 1$ and residue $r < q$, letting $m_0 = \lfloor m/p \rfloor$, $m_1 = m - m_0$, $B = 2^{m_0} \sum_{j \equiv r \pmod q} \binom{m_1}{j}$, and $L \le (m+1)^k - 1$ with $L \equiv r \pmod q$, we have $T(n^k) \ge L - B q + 1$. Choosing the anti-mean residue $r^* \equiv \lfloor m_1/2 \rfloor + 2k \pmod{4k}$ for $k = 2^t$ inflates the plain counting bound by $\exp\bigl(\Omega(k/(\log k)^2)\bigr)$ ($411\times$ at $k=16$, $12{,}885\times$ at $k=32$, $3.79 \times 10^6\times$ at $k=64$).

## Files

- [`PROOF.md`](PROOF.md) — full proofs, Hoeffding asymptotic analysis, and exact tables.
- [`verify_345.py`](verify_345.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos345.lean`](../lean/Erdos345.lean) — pure Lean 4 (`v4.37.1`, zero mathlib, `0 sorry`, `0 native_decide`) end-to-end formalization of Theorems 1–3 directly from `IsThreshold`.
- [`SUBMISSION_345.md`](SUBMISSION_345.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_345.py
cd ../lean && lake build
```
