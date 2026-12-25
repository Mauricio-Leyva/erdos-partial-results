# Erdős #893 — Uniform Fourfold Bound to $2^{20}-1$, Eightfold Obstruction, and Exponential Ray Bound

## Problem Statement

Let $\tau(m)$ denote the number of positive divisors of $m$, and define
$$f(n) := \sum_{k=1}^{n} \tau(2^k - 1).$$
Erdős Problem #893 asks whether
$$\frac{f(2n)}{f(n)} \longrightarrow \infty \qquad \text{as } n \to \infty.$$

The problem remains **open**. Kovač and Luca (`arXiv:2506.04883v4`, 2025/2026) proved unconditionally that $\limsup_{n\to\infty} f(2n)/f(n) = \infty$. The earlier working report at `erdosproblemaday.com/report/893` proved the uniform lower bound $f(2n)/f(n) > 2$ for all $n \ge 1$, the Bang–Zsigmondy inequality $B(k) := \tau(2^k + 1) \ge 2^{h(k)}$ where $h(k) = \tau(r) - \mathbf{1}_{\{a=0,\,3\mid r\}}$ for $k = 2^a r$ ($r$ odd), and the fourfold bound with dyadic-ray obstruction
$$f(2n) \ge 4f(n) - 2P(n) - 2\mathbf{1}_{\{n\ge 3\}} + n, \qquad P(n) := \sum_{2^a \le n} A(2^a),$$
along with an independent exact certificate of $f(2n)/f(n)$ through $n = 138$ (and noted Kovač–Luca's database-assisted table through $n = 603$).

## Notation

Write $A(k) := \tau(2^k - 1)$ and $B(k) := \tau(2^k + 1)$. Since $\gcd(2^k - 1, 2^k + 1) = 1$ and $2^{2k} - 1 = (2^k - 1)(2^k + 1)$, multiplicativity of $\tau$ gives
$$A(2k) = A(k) B(k) \qquad (k \ge 1). \tag{1}$$
Splitting $f(2n)$ into even and odd indices yields
$$f(2n) = \sum_{k=1}^{n} A(k) B(k) + \sum_{k=1}^{n} A(2k - 1). \tag{2}$$

---

## Theorem 1 (Uniform Bound $f(2n)/f(n) > 4$ for $33 \le n \le 2^{20}-1$, and $\ge 3$ for $1 \le n \le 2^{20}-1$)

**Status:** Rigorous modulo Bang–Zsigmondy (every Fermat divisor and every $n \le 32$ is verified from scratch in `verify_893.py` with zero external databases).

For every integer $n$ with $16 \le n \le 2^{20} - 1 = 1{,}048{,}575$,
$$f(2n) \ge 4f(n) + 2n - 65. \tag{3}$$
Consequently:
1. $f(2n)/f(n) > 4$ for all $33 \le n \le 2^{20} - 1 = 1{,}048{,}575$;
2. $f(2n)/f(n) \ge 3$ for all $1 \le n \le 2^{20} - 1 = 1{,}048{,}575$, with equality if and only if $n \in \{1, 2, 4\}$.

### Proof

First, observe that for every odd index $2k - 1$ with $k \ge 2$, we have $2^{2k-1} - 1 \ge 7 > 1$, so $A(2k - 1) \ge 2$. Together with $A(1) = 1$, this gives
$$\sum_{k=1}^{n} A(2k - 1) \ge 2n - 1 \qquad (n \ge 1). \tag{4}$$

Second, let $k = 2^a r$ with $a \ge 0$ and $r \ge 1$ odd. By the Bang–Zsigmondy theorem, for each divisor $d \mid r$, the number $2^{2^{a+1}d} - 1$ has a primitive prime divisor $q_{2^{a+1}d}$ (distinct across different $d$ because their multiplicative orders $2^{a+1}d$ are distinct) unless $2^{a+1}d = 6$, which occurs precisely when $a = 0$ and $d = 3$. Since $r/d$ is odd and $2^{2^a d} \equiv -1 \pmod{q_{2^{a+1}d}}$, each such prime satisfies $2^k = (2^{2^a d})^{r/d} \equiv (-1)^{r/d} = -1 \pmod{q_{2^{a+1}d}}$, hence divides $2^k + 1$. Thus $\omega(2^k + 1) \ge h(k) := \tau(r) - \mathbf{1}_{\{a=0,\,3\mid r\}}$, and therefore $B(k) \ge 2^{h(k)}$.

When can $B(k) < 4$? Necessarily $h(k) \le 1$, which implies either:
- $r = 1$, so $k = 2^a$ ($a \ge 0$), and $2^k + 1 = F_a := 2^{2^a} + 1$ is the $a$-th Fermat number; or
- $a = 0$, $3 \mid r$, and $\tau(r) = 2$, so $k = 3$, where $B(3) = \tau(9) = 3$.

For $5 \le a \le 19$, `verify_893.py` checks an explicit integer $d_a$ satisfying $1 < d_a < F_a$ (via bit length) and $2^{2^a} \equiv -1 \pmod{d_a}$ (via $a$ repeated squarings modulo $d_a$). Hence $F_a$ is composite for every $5 \le a \le 19$. Moreover, for every $a \ge 1$, the exponent $2^a$ is even, so
$$F_a = 2^{2^a} + 1 = 4^{2^{a-1}} + 1 \equiv 1 + 1 = 2 \pmod{3}.$$
Since $2$ is not a quadratic residue modulo $3$, $F_a$ is not a perfect square. Any composite non-square integer has at least $4$ positive divisors, so
$$B(2^a) = \tau(F_a) \ge 4 \qquad \text{for all } 5 \le a \le 19.$$

Therefore, among all $1 \le k \le 2^{20} - 1$, the **only** indices with $B(k) < 4$ are $k \in \{1, 2, 3, 4, 8, 16\}$. Their exact values are:

| $k$ | $2^k - 1$ | $A(k) = \tau(2^k-1)$ | $2^k + 1$ | $B(k) = \tau(2^k+1)$ | $(4 - B(k)) A(k)$ |
|---:|---:|---:|---:|---:|---:|
| $1$ | $1$ | $1$ | $3$ | $2$ | $2$ |
| $2$ | $3$ | $2$ | $5$ | $2$ | $4$ |
| $3$ | $7$ | $2$ | $9$ | $3$ | $2$ |
| $4$ | $15$ | $4$ | $17$ | $2$ | $8$ |
| $8$ | $255$ | $8$ | $257$ | $2$ | $16$ |
| $16$ | $65535$ | $16$ | $65537$ | $2$ | $32$ |

The total deficit is $C = 2 + 4 + 2 + 8 + 16 + 32 = 64$. Substituting (4) and $B(k) \ge 4$ for all other $k \le 2^{20}-1$ into (2) gives
$$f(2n) \ge 4f(n) - 64 + (2n - 1) = 4f(n) + 2n - 65 \qquad (16 \le n \le 2^{20} - 1).$$
For $n \ge 33$, we have $2n - 65 \ge 1 > 0$, proving (1). Finally, `verify_893.py` factors $2^k - 1$ from scratch for all $1 \le k \le 64$ (using deterministic Miller–Rabin well below $\psi_{13} \approx 3.317 \times 10^{24}$) and verifies $f(2n)/f(n) \ge 3$ for all $1 \le n \le 32$, with equality precisely at $n = 1, 2, 4$. This proves (2). $\square$

### Remark (Conditional extension to $2^{33} - 1$)

Every Fermat number $F_a$ for $5 \le a \le 32$ is known to be composite (in particular, $F_{20}$ was proved composite by Buell and Young in 1987, $F_{22}$ by Crandall et al. in 1995, and $F_{24}$ by Mayer, Papadopoulos, and Crandall in 1999; explicit factors for $F_{21}$ and $F_{23}$ are also checked in `verify_893.py`). Conditional on those published compositeness certificates, the exact same argument yields $f(2n)/f(n) > 4$ for all $33 \le n \le 2^{33} - 1 \approx 8.59 \times 10^9$. Only the self-contained range $n \le 2^{20} - 1$ is claimed unconditionally from our script.

---

## Theorem 2 (Exact Classification of $B(k) < 8$ and Eightfold Lower Bound)

**Status:** Rigorous modulo Bang–Zsigmondy.

Define
$$P(n) := \sum_{\substack{2^a \le n \\ a \ge 0}} A(2^a), \qquad Q(n) := \sum_{\substack{2^a p \le n \\ a \ge 0,\, p \text{ odd prime}}} A(2^a p).$$
Then for every $n \ge 1$,
$$f(2n) \ge 8f(n) - 6P(n) - 4Q(n) - 2\mathbf{1}_{\{n \ge 3\}} + 2n - 1. \tag{5}$$
Moreover, for every $16 \le n \le 2^{20} - 1$,
$$f(2n) \ge 8f(n) - 4P(n) - 4Q(n) + 2n - 65. \tag{6}$$
In particular, if $P(n) + Q(n) = o(f(n))$, then $\liminf_{n\to\infty} f(2n)/f(n) \ge 8$.

### Proof

Using $B(k) \ge 2^{h(k)}$, we have $B(k) \ge 8$ whenever $h(k) \ge 3$. For $k = 2^a r$ ($r$ odd), $h(k) = \tau(r) - \mathbf{1}_{\{a=0,\,3\mid r\}} < 3$ holds if and only if:
- $\tau(r) = 1$, i.e., $r = 1$, so $k = 2^a$ ($B(k) \ge 2$, deficit $\le 6$);
- $\tau(r) = 2$, i.e., $r = p$ an odd prime, so $k = 2^a p$ ($B(k) \ge 4$ except at $k = 3$ where $B(3) = 3$, giving deficit $\le 4$, plus an extra $1 \cdot A(3) = 2$ at $k = 3$); or
- $a = 0$, $3 \mid r$, and $\tau(r) = 3$, i.e., $r = p^2$ with $3 \mid p$, which forces $p = 3$ and $k = 9$.

For the single exception $k = 9$, direct computation gives
$$B(9) = \tau(2^9 + 1) = \tau(513) = \tau(3^3 \cdot 19) = 4 \cdot 2 = 8.$$
Hence every $k \notin \{2^a\} \cup \{2^a p : p \text{ odd prime}\}$ satisfies $B(k) \ge 8$. Substituting these bounds and (4) into (2) gives (5). For $16 \le n \le 2^{20} - 1$, Theorem 1 gives $B(2^a) \ge 4$ for $5 \le a \le 19$ (deficit $\le 4$ instead of $6$), and the extra deficit on $\{1,2,3,4,8,16\}$ beyond $4A(k)$ is exactly $64$, yielding (6). $\square$

---

## Theorem 3 (Exponential Divisor Lower Bound on $A(2^a r)$)

**Status:** Rigorous modulo Bang–Zsigmondy.

For every integer $a \ge 0$ and every odd integer $r \ge 1$,
$$\omega(2^{2^a r} - 1) \ge (a + 1)\tau(r) - 1 - \mathbf{1}_{\{a \ge 1,\, 3 \mid r\}},$$
and hence
$$A(2^a r) = \tau(2^{2^a r} - 1) \ge 2^{(a+1)\tau(r) - 1 - \mathbf{1}_{\{a \ge 1,\, 3 \mid r\}}}. \tag{7}$$

### Proof

Write $k = 2^a r$ with $r$ odd. The positive divisors of $k$ are precisely $m = 2^j d$ for $0 \le j \le a$ and $d \mid r$, giving $(a + 1)\tau(r)$ distinct divisors in total. For each such $m$, the Bang–Zsigmondy theorem guarantees a primitive prime divisor $q_m$ of $2^m - 1$ (having multiplicative order $m$ modulo $q_m$, hence distinct across distinct $m$, and dividing $2^k - 1$ since $m \mid k$) except for $m = 1$ (always present) and $m = 6$ (present if and only if $a \ge 1$ and $3 \mid r$). Thus $\omega(2^k - 1) \ge (a+1)\tau(r) - 1 - \mathbf{1}_{\{a \ge 1,\, 3 \mid r\}}$, and since $\tau(M) \ge 2^{\omega(M)}$ for every $M \ge 1$, (7) follows. $\square$

---

## What Remains Open

None of Theorems 1–3 proves $f(2n)/f(n) \to \infty$ as $n \to \infty$. Even proving $\liminf f(2n)/f(n) \ge 4$ unconditionally would require ruling out infinitely many Fermat primes (or proving $P(n) = o(f(n))$). Reaching $\to \infty$ requires showing that the $A(k)$-weighted mass escapes from every finite level set $\{k : h(k) \le H\}$ (or an alternative analytic idea).

## How to Verify

```bash
python verify_893.py
```

Pure Python 3 (`stdlib` only), runs in under 0.1 seconds.
