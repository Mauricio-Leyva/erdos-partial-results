# Erdős #313 — Squarefree Characterization, Exact Small-Support Classification, and Odd Lower Bound for Primary Pseudoperfect Numbers

## Problem Statement

Erdős Problem #313 asks whether there are infinitely many pairs $(m, P)$ where $m \ge 2$ is an integer and $P$ is a nonempty finite set of distinct primes such that
$$\sum_{p \in P} \frac{1}{p} = 1 - \frac{1}{m}. \tag{1}$$
Equivalently, these are the **primary pseudoperfect numbers** (OEIS [A054377](https://oeis.org/A054377)). The problem remains **open** (see also Han Wang, *Port Fillings for Primary Pseudoperfect Numbers*, `arXiv:2605.21518`, May 2026, for recent conditional/structural work).

We prove three self-contained unconditional results (with the arithmetic ingredients and first 6 terms of A054377 kernel-verified in pure Lean 4: `lean/Erdos313.lean`).

---

## Theorem 1 (Exact Squarefree Characterization: $m = \prod_{p \in P} p$)

**Status:** Unconditional elementary-rigorous.

Let $(m, P)$ be any solution of (1) with $m \ge 2$ and $P$ a nonempty finite set of distinct primes. Then
$$m = \prod_{p \in P} p.$$
In particular, $m$ is squarefree and its set of prime factors is precisely $P$.

### Proof

Set $L := \prod_{p \in P} p$. Multiplying (1) by $L$ gives
$$\frac{L}{m} = L - \sum_{p \in P} \frac{L}{p}. \tag{2}$$
Since every term on the right-hand side is an integer, $L/m \in \mathbb{Z}$, so $m \mid L$.

Conversely, fix any prime $q \in P$. For every $p \in P$ with $p \ne q$, we have $q \mid (L/p)$, and clearly $q \mid L$. Reducing (2) modulo $q$ gives
$$\frac{L}{m} \equiv -\frac{L}{q} \pmod{q}.$$
Since $L$ is squarefree, $q \nmid (L/q)$, hence $q \nmid (L/m)$. Because $L = m \cdot (L/m)$ and $q \mid L$, it follows that $q \mid m$. Since this holds for every prime $q \in P$ and the primes in $P$ are distinct, $L \mid m$. Together with $m \mid L$, we obtain $m = L$. $\square$

---

## Theorem 2 (Exact Classification for $|P| \le 3$ and Sylvester Extension)

**Status:** Unconditional elementary-rigorous.

1. **Sylvester step:** If $(m, P)$ satisfies (1) and $m + 1$ is prime, then $m + 1 \notin P$ and $\bigl(m(m+1),\, P \cup \{m+1\}\bigr)$ also satisfies (1).
2. **Complete classification for $|P| \le 3$:** The only solutions $(m, P)$ of (1) with $|P| \le 3$ are
   - $|P| = 1$: $(2, \{2\})$;
   - $|P| = 2$: $(6, \{2, 3\})$;
   - $|P| = 3$: $(42, \{2, 3, 7\})$.

### Proof

**(1)** By Theorem 1, every $p \in P$ divides $m$, so $m + 1 \notin P$ (as $\gcd(m, m+1) = 1$). Then
$$\sum_{p \in P} \frac{1}{p} + \frac{1}{m + 1} = 1 - \frac{1}{m} + \frac{1}{m + 1} = 1 - \frac{1}{m(m+1)}.$$

**(2)**
- **$|P| = 1$:** $P = \{p\}$ gives $1/p + 1/p = 1 \implies p = 2$, $m = 2$.
- **$|P| = 2$:** $P = \{p < q\}$ gives $1/p + 1/q + 1/(pq) = 1 \iff (p - 1)(q - 1) = 2$. Since $p < q$ are primes, $p - 1 = 1, q - 1 = 2 \implies p = 2, q = 3, m = 6$.
- **$|P| = 3$:** $P = \{p < q < r\}$ gives
  $$\frac{1}{p} + \frac{1}{q} + \frac{1}{r} + \frac{1}{pqr} = 1.$$
  If $p \ge 3$, then $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} + \frac{1}{pqr} \le \frac{1}{3} + \frac{1}{5} + \frac{1}{7} + \frac{1}{105} = \frac{72}{105} < 1$, impossible. Thus $p = 2$.
  Substituting $p = 2$ yields $\frac{1}{q} + \frac{1}{r} + \frac{1}{2qr} = \frac{1}{2}$, i.e., $2r + 2q + 1 = qr$, or
  $$(q - 2)(r - 2) = 5.$$
  Since $5$ is prime and $2 < q < r$, we must have $q - 2 = 1$ and $r - 2 = 5$, giving $q = 3$, $r = 7$, and $m = 42$. $\square$

---

## Theorem 3 (Odd Primary Pseudoperfect Numbers Require $|P| \ge 9$)

**Status:** Unconditional elementary-rigorous (exact `Fraction` check in `verify_313.py` and kernel-checked in `lean/Erdos313.lean`).

If $(m, P)$ is a solution of (1) with $m$ **odd** (i.e., $2 \notin P$), then
$$|P| \ge 9 \qquad \text{and} \qquad m \ge 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23 \cdot 29 = 3{,}234{,}846{,}615.$$

### Proof

Let $P = \{q_1 < q_2 < \cdots < q_k\}$ consist of $k$ distinct odd primes. Since $p_{i+1}$ denotes the $(i+1)$-st prime ($p_2 = 3, p_3 = 5, \dots$), we have $q_i \ge p_{i+1}$ for every $1 \le i \le k$, and hence
$$1 = \sum_{i=1}^{k} \frac{1}{q_i} + \frac{1}{\prod_{i=1}^{k} q_i} \le \sum_{i=2}^{k+1} \frac{1}{p_i} + \frac{1}{\prod_{i=2}^{k+1} p_i}.$$
If $k \le 8$, the right-hand side is bounded above by the $k = 8$ value (for $P_8 = \{3, 5, 7, 11, 13, 17, 19, 23\}$; note that for $k = 1$, $1/3 + 1/3 = 2/3 < 1$, and for $2 \le k \le 7$, adding $1/p_{k+2}$ strictly exceeds replacing $1/\prod_{i=2}^{k+1} p_i$ by $1/\prod_{i=2}^{k+2} p_i$ because $p_{k+2} \le \prod_{i=2}^{k+1} p_i$). Exact rational arithmetic (`verify_313.py`) shows that
$$\sum_{p \in \{3,5,7,11,13,17,19,23\}} \frac{1}{p} + \frac{1}{111{,}546{,}435} = \frac{15{,}918{,}569}{15{,}935{,}205} \approx 0.998956 < 1.$$
Hence $k \ge 9$, and $m = \prod_{i=1}^k q_i \ge \prod_{i=2}^{10} p_i = 3{,}234{,}846{,}615$. $\square$

---

## How to Verify

```bash
python verify_313.py
cd ../lean && lake build
```
