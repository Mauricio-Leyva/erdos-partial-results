# Erdős #1053 — Exponential Lower Bound on $P^+(n)$, Exact $\omega_{\min}(k)$/$P_{\min}(k)$ Tables, and Generalized Odd $2$-adic Structure

## Problem Statement

A positive integer $n$ is called **$k$-perfect** (or multiply perfect) if $\sigma(n) = k n$, where $\sigma(n) = \sum_{d\mid n} d$. Erdős Problem #1053 asks whether
$$k = o(\log\log n)$$
for all multiply-perfect numbers $n$ with $\sigma(n) = k n$.

The problem remains **open**. Robin (1984) proved unconditionally that $\sigma(n)/n < e^\gamma \log\log n + 0.6483/\log\log n$ for $n \ge 3$, which yields $k \le (e^\gamma + o(1)) \log\log n$ (a constant factor, not $o(\log\log n)$). The earlier working report at `erdosproblemaday.com/report/1053` established the Euler-product support-defect equivalence with $\sum_{p \le \log n,\, p \nmid n} 1/p \to \infty$, classified all squarefree cases, noted the trivial bound $k < P^+(n)$ (largest prime factor), and audited the known multiply-perfect numbers through $10^8$.

We prove three self-contained partial results that strengthen the structural bounds on $P^+(n)$, $\omega(n)$, and odd $k$-perfect numbers.

---

## Theorem 1 (Explicit-Mertens Exponential Lower Bound on $P^+(n)$)

**Status:** Explicit-Mertens consequence — rigorous modulo Rosser–Schoenfeld (1962, Theorem 8) for $k \ge 11$, and verified directly for $k \in \{9, 10\}$ in `verify_1053.py`.

Let $n > 1$ satisfy $\sigma(n) = k n$ with integer $k \ge 9$, and let $P := P^+(n)$ be the largest prime factor of $n$. Set $K := e^{-\gamma} k$. Then
$$P^+(n) > \exp\!\left(\frac{K + \sqrt{K^2 - 2}}{2}\right) > \exp\!\left(e^{-\gamma} k - \frac{1}{e^{-\gamma} k}\right). \tag{1}$$
Moreover, if $k \ge 11$ (which forces $P \ge 461 \ge 286$), or more generally whenever $P \ge 286$, and $q \le P$ is the smallest prime **not** dividing $n$, the same inequality holds with $K$ replaced by $\frac{q}{q-1} e^{-\gamma} k$.

*(This improves the linear bound $P^+(n) > k$ noted in `report/1053` to an exponential bound in $k$.)*

### Proof

Since $\sigma(p^a)/p^a = (1 - p^{-(a+1)})/(1 - p^{-1}) < p/(p-1)$ for every prime power $p^a$, we have
$$k = \frac{\sigma(n)}{n} < \prod_{p \mid n} \frac{p}{p-1} \le \prod_{p \le P} \frac{p}{p-1}. \tag{2}$$
By Rosser–Schoenfeld (1962, *Approximate formulas for some functions of prime numbers*, Theorem 8), for every real $x \ge 286$,
$$\prod_{p \le x} \frac{p}{p-1} < e^\gamma (\log x) \left(1 + \frac{1}{2(\log x)^2}\right). \tag{3}$$
For $k \ge 11$, exact rational verification in `verify_1053.py` shows that $\prod_{p \le 460} p/(p-1) \le 11$, so (2) forces $P \ge 461 \ge 286$. Writing $u := \log P \ge \log 286 > 1/\sqrt{2}$ and combining (2) and (3) gives
$$u + \frac{1}{2u} > K := e^{-\gamma} k.$$
Equivalently, $u^2 - K u + \tfrac{1}{2} > 0$. Since $K = e^{-\gamma} k > \sqrt{2}$ for all $k \ge 3$, and for $k \ge 11$ we have
$$\frac{K - \sqrt{K^2 - 2}}{2} = \frac{1}{K + \sqrt{K^2 - 2}} < \frac{1}{K} < \frac{1}{6} < \log 286 \le u,$$
the variable $u$ must exceed the **larger** root of $u^2 - Ku + \tfrac{1}{2} = 0$:
$$u > \frac{K + \sqrt{K^2 - 2}}{2}.$$
The weaker inequality $(K + \sqrt{K^2 - 2})/2 > K - 1/K$ holds for all $K > \sqrt{2}$, since $\sqrt{K^2 - 2} > K - 2/K \iff K^2 - 2 > K^2 - 4 + 4/K^2 \iff K^2 > 2$.

For $k \in \{9, 10\}$, `verify_1053.py` certifies $P_{\min}(9) = 149$ and $P_{\min}(10) = 257$ with exact rational arithmetic (`Fraction`), and checks numerically (with wide margin) that $\log P_{\min}(k) > (K + \sqrt{K^2 - 2})/2$ ($149 > 141.48$ for $k = 9$, and $257 > 250.66$ for $k = 10$).

Finally, if $q \le P$ is the least prime not dividing $n$, then removing $q/(q-1)$ from the right-hand side of (2) multiplies the left-hand side by $q/(q-1) > 1$, so the identical argument holds with $K$ replaced by $\frac{q}{q-1} e^{-\gamma} k$ (whenever $P \ge 286$). $\square$

---

## Theorem 2 (Exact Unconditional $\omega_{\min}(k)$, $P_{\min}(k)$, and Odd Multiperfect Transfer)

**Status:** Unconditional elementary-rigorous; all values verified with exact `Fraction` arithmetic in `verify_1053.py`.

Let $p_1 < p_2 < \cdots$ be the primes in increasing order. Define $\omega_{\min}(k)$ to be the least $m$ such that $\prod_{i=1}^m p_i/(p_i - 1) > k$, and $P_{\min}(k) := p_{\omega_{\min}(k)}$. Because $x \mapsto x/(x-1)$ is strictly decreasing for $x > 1$, every integer $n$ with $\sigma(n) = k n$ satisfies
$$\omega(n) \ge \omega_{\min}(k), \qquad P^+(n) \ge P_{\min}(k), \qquad n \ge \prod_{i=1}^{\omega_{\min}(k)} p_i.$$
Moreover, if $n$ is **odd** ($2 \nmid n$), then $\prod_{p \mid n} p/(p-1) > k \iff 2 \prod_{p \mid n} p/(p-1) > 2k$, so
$$\omega(n) \ge \omega_{\min}(2k) - 1, \qquad P^+(n) \ge P_{\min}(2k). \tag{4}$$

Exact values verified in `verify_1053.py` (see also [OEIS A005579](https://oeis.org/A005579) for the $\omega_{\min}(k)$ sequence):

| $k$ | $\omega_{\min}(k)$ | $P_{\min}(k)$ | $\omega_{\min}^{\text{odd}}(k)$ | $P_{\min}^{\text{odd}}(k)$ |
|---:|---:|---:|---:|---:|
| $2$ | $2$ | $3$ | $3$ | $7$ |
| $3$ | $3$ | $5$ | $8$ | $23$ |
| $4$ | $4$ | $7$ | $21$ | $79$ |
| $5$ | $6$ | $13$ | $54$ | $257$ |
| $6$ | $9$ | $23$ | $141$ | $821$ |
| $7$ | $14$ | $43$ | — | — |
| $8$ | $22$ | $79$ | — | — |
| $9$ | $35$ | $149$ | — | — |
| $10$ | $55$ | $257$ | — | — |
| $11$ | $89$ | $461$ | — | — |
| $12$ | $142$ | $821$ | — | — |

In particular, any $12$-perfect number (the smallest multiplicity for which no example is currently known) satisfies $\omega(n) \ge 142$, $P^+(n) \ge 821$, and $n \ge \prod_{i=1}^{142} p_i > 10^{338}$.

---

## Theorem 3 (Generalized Euler $2$-adic Structure of Odd $k$-Perfect Numbers)

**Status:** Unconditional elementary-rigorous.

Let $n$ be an **odd** positive integer with $\sigma(n) = k n$ ($k \ge 2$). Write $v_2$ for the $2$-adic valuation. Then:
1. If $k$ is **odd**, then $n = m^2$ is a perfect square.
2. If $k \equiv 2 \pmod{4}$, then $n = q^e m^2$ for a unique odd prime $q \nmid m$ with $q \equiv e \equiv 1 \pmod{4}$. *(For $k = 2$, this recovers Euler's classical structure theorem for odd perfect numbers.)*
3. If $k \equiv 4 \pmod{8}$, then either:
   - $n = q_1^{e_1} q_2^{e_2} m^2$ with distinct odd primes $q_1, q_2 \nmid m$ and $q_i \equiv e_i \equiv 1 \pmod{4}$; or
   - $n = q^e m^2$ with $q \nmid m$ and either $(q \equiv 3 \pmod{8},\ e \equiv 1 \pmod{4})$ or $(q \equiv 1 \pmod{4},\ e \equiv 3 \pmod{8})$.

### Proof

For any odd prime $p$ and integer $a \ge 0$, write $\sigma(p^a) = 1 + p + \cdots + p^a \equiv a + 1 \pmod{2}$.
- If $a$ is even, $\sigma(p^a)$ is odd, so $v_2(\sigma(p^a)) = 0$.
- If $a$ is odd, we factor
  $$\sigma(p^a) = (p + 1)\bigl(1 + p^2 + p^4 + \cdots + p^{a-1}\bigr).$$
  The second factor has $(a + 1)/2$ terms, each $\equiv 1 \pmod{4}$ (since $p^2 \equiv 1 \pmod{4}$). Hence
  $$1 + p^2 + \cdots + p^{a-1} \equiv \frac{a + 1}{2} \pmod{4}.$$
  Therefore, if $(a+1)/2$ is odd ($a \equiv 1 \pmod{4}$), the second factor is odd and $v_2(\sigma(p^a)) = v_2(p+1)$. If $(a+1)/2 \equiv 2 \pmod{4}$ ($a \equiv 3 \pmod{8}$), then $v_2(\text{second factor}) = 1$, so $v_2(\sigma(p^a)) = v_2(p+1) + 1$. If $(a+1)/2 \equiv 0 \pmod{4}$ ($a \equiv 7 \pmod{8}$), then $v_2(\text{second factor}) \ge 2$, so $v_2(\sigma(p^a)) \ge 1 + 2 = 3$, which is impossible when $v_2(k) \le 2$.

Now since $n$ is odd, $v_2(\sigma(n)) = v_2(k n) = v_2(k)$, so
$$\sum_{\substack{p^a \parallel n \\ a \text{ odd}}} v_2(\sigma(p^a)) = v_2(k).$$
- For $v_2(k) = 0$: no prime can have odd exponent $a$, so $n = m^2$.
- For $v_2(k) = 1$: exactly one prime $q^e \parallel n$ has odd exponent $e$, and $v_2(\sigma(q^e)) = 1$. Since $v_2(q + 1) \ge 1$ for every odd prime $q$, this forces $v_2(q + 1) = 1$ ($q \equiv 1 \pmod{4}$) and $v_2((e+1)/2) = 0$ ($e \equiv 1 \pmod{4}$).
- For $v_2(k) = 2$: either two distinct primes contribute $1$ each (giving $q_i \equiv e_i \equiv 1 \pmod{4}$), or a single prime $q^e \parallel n$ contributes $v_2(\sigma(q^e)) = 2$. In the latter case, either $v_2(q+1) = 2$ and $e \equiv 1 \pmod{4}$ (so $q \equiv 3 \pmod{8}$ and $e \equiv 1 \pmod{4}$), or $v_2(q+1) = 1$ and $v_2(\text{second factor}) = 1$ (so $q \equiv 1 \pmod{4}$ and $e \equiv 3 \pmod{8}$). $\square$

---

## Note on Proof Status

In Theorem 1, $P \ge 461 \ge 286$ for $k \ge 11$ ensures the Rosser–Schoenfeld inequality applies unconditionally. For $k \ge 11$, note that $K = e^{-\gamma} k > 6.17$, and the proof needs $u > (K - \sqrt{K^2-2})/2$, which holds since $(K - \sqrt{K^2-2})/2 = 1/(K + \sqrt{K^2-2}) < 1/K < 1/6 < \log 286 \le u$. None of Theorems 1–3 settles the full conjecture $k = o(\log\log n)$, which remains open.

## How to Verify

```bash
python verify_1053.py
```

Pure Python 3 (`stdlib` only), runs in under 0.1 seconds.
