# Erdős #893 — Uniform Fourfold Bound to $2^{20}-1$ and Eightfold Obstruction

> **Public review (`VERIFIED`, 2026-12-26):** https://erdosproblemaday.com/submission/b4pd7y  
> *Note:* `lean/Erdos893.lean` verifies the arithmetic ingredients (Fermat proper divisors, mod 3 non-squareness, deficit 64, surplus at $n \ge 33$, and $2^9+1 = 3^3 \cdot 19$); it does not prove Theorem 1 itself.

Partial result on [Erdős Problem #893](https://erdosproblemaday.com/problem/893):

> Let $f(n) = \sum_{k=1}^{n} \tau(2^k - 1)$. Does $f(2n)/f(n) \to \infty$ as $n \to \infty$?

The full problem remains **open**. Building on the Bang–Zsigmondy framework of the working report (`erdosproblemaday.com/report/893`), we prove three self-contained partial results:

1. **Theorem 1 (Unconditional modulo Bang–Zsigmondy, self-contained):**
   - $f(2n) \ge 4f(n) + 2n - 65$ for all $16 \le n \le 2^{20} - 1 = 1{,}048{,}575$.
   - $f(2n)/f(n) > 4$ for all $33 \le n \le 2^{20} - 1 = 1{,}048{,}575$.
   - $f(2n)/f(n) \ge 3$ for all $1 \le n \le 2^{20} - 1 = 1{,}048{,}575$ (equality iff $n \in \{1, 2, 4\}$).
   - *(Remark: conditional on published compositeness proofs for $F_{20}, F_{22}, F_{24}$, the same bound extends to $n \le 2^{33} - 1$.)*
2. **Theorem 2 (Eightfold lower bound & exact classification of $B(k) < 8$):**
   - $f(2n) \ge 8f(n) - 6P(n) - 4Q(n) - 2\mathbf{1}_{\{n\ge 3\}} + 2n - 1$ for all $n \ge 1$, where $P(n) = \sum_{2^a \le n} A(2^a)$ and $Q(n) = \sum_{2^a p \le n,\, p\text{ odd prime}} A(2^a p)$, refined to $8f(n) - 4P(n) - 4Q(n) + 2n - 65$ for $16 \le n \le 2^{20} - 1$.
3. **Theorem 3 (Exponential divisor bound on $A(2^a r)$):**
   - $A(2^a r) \ge 2^{(a+1)\tau(r) - 1 - \mathbf{1}_{\{a \ge 1,\, 3 \mid r\}}}$ for all $a \ge 0$ and odd $r \ge 1$.

## Files

- [`PROOF.md`](PROOF.md) — full proofs and exact status labels.
- [`verify_893.py`](verify_893.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`SUBMISSION_893.md`](SUBMISSION_893.md) — ready-to-paste summary and AI attribution.

## Run Verification

```bash
python verify_893.py
```
