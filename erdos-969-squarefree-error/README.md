# Erdős #969 — Elementary Explicit Squarefree Error Bound (Superseded Exposition)

> **Status note (2026-12-25 literature check):** **Do not submit as a new partial bound.** Although the proofs below are self-contained and verified, **Moser & MacLeod (1966)** (*Canad. Math. Bull.* 9) already proved $|E(x)| < \sqrt{x}$ for all $x \ge 1$ and $|E(x)| < \frac{1}{2}\sqrt{x}$ for all $x \ge 8$, and **Cohen, Dress & El Marraki** further improved the explicit constant. This folder is kept strictly as an audited elementary exposition.

Partial result on [Erdős Problem #969](https://erdosproblemaday.com/problem/969):

> What is the true order of magnitude of $E(x) = Q(x) - \frac{6}{\pi^2} x$, where $Q(x) = \sum_{n \le x} \mu^2(n)$?

The full problem remains **open**. Building on `erdosproblemaday.com/report/969`, we prove a completely elementary, zero-external-theorem explicit bound improving the textbook $|E(x)| \le 2\sqrt{x}$:

1. **Theorem 1 (Finite-sieve bound on $Q(t)$):** For any nonempty finite prime set $S$, $Q(t) \le Q_S(t)$ and $|Q_S(t) - c_S t| < 2^{|S|-1}$, giving $Q(t) < \frac{16}{25} t + 4$ for $S = \{2, 3, 5\}$.
2. **Theorem 2 (Explicit unconditional bound on $|E(x)|$):** Applying Abel summation to the $S$-free indicator in the tail gives, for **every** real $x \ge 36$,
   $$|E(x)| < \frac{32}{25}\sqrt{x} + \frac{3518}{225} < 1.28\sqrt{x} + 16.$$
3. **Theorem 3 (Jump bound):** $|E(n) - E(n-1)| \le 6/\pi^2 < 0.608$ for all $n \ge 1$.

## Files

- [`PROOF.md`](PROOF.md) — complete proofs and exact status labels.
- [`verify_969.py`](verify_969.py) — standalone pure-Python (`stdlib`-only) verifier (`~1.2 s`).
- [`SUBMISSION_969.md`](SUBMISSION_969.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_969.py
```
