# Erdős #313 — Squarefree Characterization, Elementary Classification ($|P| \le 4$), and Coprime-to-6 / Odd Lower Bounds for Primary Pseudoperfect Numbers

## Problem Statement

Erdős Problem #313 asks whether there are infinitely many pairs $(m, P)$ where $m \ge 2$ is an integer and $P$ is a nonempty finite set of distinct primes such that
$$\sum_{p \in P} \frac{1}{p} = 1 - \frac{1}{m}. \tag{1}$$
Equivalently, these are the **primary pseudoperfect numbers** (OEIS [A054377](https://oeis.org/A054377)). The problem remains **open**.

### Prior Literature Context (Honest Attribution)

Several classical and recent results already establish much stronger bounds than elementary reciprocal-sum arguments alone:
- **Butske, Jaje, and Mayernik (2000)** (*Math. Comp.* 69, 407–420) proved that for every $1 \le r \le 8$, there is a **unique** primary pseudoperfect number with $r$ distinct prime factors (all 8 of which are even), which already subsumes our $|P| \le 4$ classification and the odd bound $|P| \ge 9$.
- **Sondow and MacMillan (2017)** studied residues modulo $288$ and connections to the Erdős–Moser equation.
- **Han Wang** (*Port Fillings for Primary Pseudoperfect Numbers*, `arXiv:2605.21518`, May 2026) constructed new 9- and 10-prime-factor primary pseudoperfect numbers ($N_9$ and $N_{10}$).
- **Fabián Arévalo** reported a computational exclusion showing odd primary pseudoperfect numbers require $|P| \ge 14$, and **Nikolaos Mavrotheris** (*Characteristic-Vector Congruences for Weak Primary Pseudoperfect and Giuga numbers*, Aug 2026) proved via van der Blij's theorem on unimodular star lattices that every odd primary pseudoperfect number satisfies $|P| \equiv 0 \pmod 8$, forcing $|P| \ge 16$ (and even solutions satisfy $m \equiv 4|P| - 2 \pmod{32}$).

Accordingly, the results below are presented as **self-contained, elementary, pure-Lean-4-verified proofs** (with explicit primality verification in `lean/Erdos313.lean`), together with the elementary **coprime-to-6** bound $|P| \ge 27$ (which combined with Mavrotheris 2026's $|P| \equiv 0 \pmod 8$ implies $|P| \ge 32$).

---

## Theorem 1 (Exact Squarefree Characterization: $m = \prod_{p \in P} p$)

**Status:** Classical, unconditional elementary-rigorous.

Let $(m, P)$ be any solution of (1) with $m \ge 2$ and $P$ a nonempty finite set of distinct primes. Then
$$m = \prod_{p \in P} p.$$
In particular, $m$ is squarefree and its set of prime factors is precisely $P$.

### Proof

Set $L := \prod_{p \in P} p$. Multiplying (1) by $L$ gives
$$\frac{L}{m} = L - \sum_{p \in P} \frac{L}{p}. \tag{2}$$
Since every term on the right-hand side is an integer, $L/m \in \mathbb{Z}_{>0}$, so $m \mid L$.

Conversely, fix any prime $q \in P$. For every $p \in P$ with $p \ne q$, we have $q \mid (L/p)$, and clearly $q \mid L$. Reducing (2) modulo $q$ gives $\frac{L}{m} \equiv -\frac{L}{q} \pmod{q}$. Since $L$ is squarefree, $q \nmid (L/q)$, hence $q \nmid (L/m)$. Because $L = m \cdot (L/m)$ and $q \mid L$, it follows that $q \mid m$. Since this holds for every prime $q \in P$ and the primes in $P$ are distinct, $L \mid m$. Together with $m \mid L$, we obtain $m = L$. $\square$

---

## Theorem 2 (Sylvester Extension & Elementary Classification for $|P| \le 4$)

**Status:** Unconditional elementary-rigorous (subsumed by Butske–Jaje–Mayernik 2000 for $|P| \le 8$; arithmetic & primality steps kernel-verified in `lean/Erdos313.lean`).

1. **Sylvester step:** If $(m, P)$ satisfies (1) and $m + 1$ is prime, then $m + 1 \notin P$ and $\bigl(m(m+1),\, P \cup \{m+1\}\bigr)$ also satisfies (1).
2. **Complete elementary classification for $|P| \le 4$:** The only solutions $(m, P)$ of (1) with $|P| \le 4$ are
   - $|P| = 1$: $(2, \{2\})$;
   - $|P| = 2$: $(6, \{2, 3\})$;
   - $|P| = 3$: $(42, \{2, 3, 7\})$;
   - $|P| = 4$: $(1806, \{2, 3, 7, 43\})$.

### Proof

**(1)** By Theorem 1, every $p \in P$ divides $m$, so $m + 1 \notin P$ (as $\gcd(m, m+1) = 1$). Then
$$\sum_{p \in P} \frac{1}{p} + \frac{1}{m + 1} = 1 - \frac{1}{m} + \frac{1}{m + 1} = 1 - \frac{1}{m(m+1)}.$$

**(2)**
- **$|P| = 1$:** $1/p + 1/p = 1 \implies p = 2$, $m = 2$.
- **$|P| = 2$:** $p < q$ gives $1/p + 1/q + 1/(pq) = 1 \iff (p - 1)(q - 1) = 2 \implies p = 2, q = 3, m = 6$.
- **$|P| = 3$:** $p < q < r$. If $p \ge 3$, then $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} + \frac{1}{pqr} \le \frac{1}{3} + \frac{1}{5} + \frac{1}{7} + \frac{1}{105} = \frac{72}{105} < 1$, impossible. Thus $p = 2$, and $\frac{1}{q} + \frac{1}{r} + \frac{1}{2qr} = \frac{1}{2} \iff (q - 2)(r - 2) = 5$. Since $5$ is prime and $2 < q < r$, $q = 3$, $r = 7$, $m = 42$.
- **$|P| = 4$:** $p < q < r < s$. By Theorem 3(a) below ($k = 4 \le 8$), $p = 2$. If $q \ge 5$, then $r \ge 7, s \ge 11$ and
  $$\frac{1}{2} + \frac{1}{q} + \frac{1}{r} + \frac{1}{s} + \frac{1}{2qrs} \le \frac{1}{2} + \frac{1}{5} + \frac{1}{7} + \frac{1}{11} + \frac{1}{770} = \frac{720}{770} < 1,$$
  impossible (`k4_p2_qge5_lt_one` in `lean/Erdos313.lean`). Hence $q = 3$. Substituting $p = 2, q = 3$ yields $\frac{1}{r} + \frac{1}{s} + \frac{1}{6rs} = \frac{1}{6}$, i.e., $6r + 6s + 1 = rs$. If $r = 5$, then $30 + 6s + 1 = 5s$ has no positive solution; hence $r \ge 7 > 6$ and $s > 6$, giving
  $$(r - 6)(s - 6) = 37$$
  (`k4_algebra` in `lean/Erdos313.lean`). Since $37$ is prime (`prime_37`) and $0 < r - 6 < s - 6$, necessarily $r - 6 = 1$ and $s - 6 = 37$, giving $r = 7, s = 43, m = 1806$. $\square$

---

## Theorem 3 (Elementary Odd and Coprime-to-6 Lower Bounds)

**Status:** Unconditional elementary-rigorous (exact `Fraction` checks in `verify_313.py` and kernel-verified for all $k \le 8$ and $k = 26$ in `lean/Erdos313.lean`; note that part (a) is superseded in the literature by BJM 2000, Arévalo, and Mavrotheris 2026).

Let $(m, P)$ be a solution of (1).
1. **Odd case ($2 \notin P$):** $|P| \ge 9$ and $m \ge \prod_{i=2}^{10} p_i = 3{,}234{,}846{,}615$.
2. **Coprime-to-6 case ($\gcd(m, 6) = 1$, i.e., $2, 3 \notin P$):** $|P| \ge 27$ and
   $$m \ge \prod_{i=3}^{29} p_i = 5 \cdot 7 \cdot 11 \cdots 109 = 46{,}622{,}499{,}469{,}642{,}489{,}363{,}046{,}026{,}978{,}677{,}968{,}279{,}166{,}205 \quad (44\text{ digits}).$$
   *(Remark: Combined with Mavrotheris's Aug 2026 congruence $|P| \equiv 0 \pmod 8$ for odd primary pseudoperfect numbers, any solution coprime to $6$ must satisfy $|P| \ge 32$.)*

### Proof

**(1)** Let $P = \{q_1 < \cdots < q_k\}$ consist of $k$ odd primes, so $q_i \ge p_{i+1}$. Thus $1 = \sum_{i=1}^k 1/q_i + 1/\prod q_i \le \sum_{i=2}^{k+1} 1/p_i + 1/\prod_{i=2}^{k+1} p_i$. All $k \in \{1, \dots, 8\}$ are strictly less than $1$ (each explicitly verified in `verify_313.py` and `odd_k1_lt_one`..`odd_k8_lt_one` in `lean/Erdos313.lean`, with $k = 8$ attaining $15{,}918{,}569 / 15{,}935{,}205 \approx 0.998956 < 1$). Hence $k \ge 9$ and $m \ge \prod_{i=2}^{10} p_i = 3{,}234{,}846{,}615$.

**(2)** If $2, 3 \notin P$, then $q_i \ge p_{i+2}$ (starting from $p_3 = 5$). For $k = 1$, $1/5 + 1/5 = 2/5 < 1$. For $2 \le k \le 25$, letting $Q_k := \prod_{i=3}^{k+2} p_i$, replacing $k$ by $k + 1$ changes $\sum_{i=3}^{k+2} 1/p_i + 1/Q_k$ by $(Q_k + 1 - p_{k+3})/(Q_k p_{k+3}) > 0$ (since $Q_2 = 35 > 11 = p_5$ and $Q_k \ge 35 \cdot 11^{k-2} > p_{k+3}$). Hence every $k \le 26$ is bounded above by the $k = 26$ value over the first 26 primes $\ge 5$ ($5, 7, \dots, 107$), which satisfies
$$\sum_{i=3}^{28} \frac{1}{p_i} + \frac{1}{\prod_{i=3}^{28} p_i} \approx 0.998439390 < 1$$
(exact rational certificate kernel-verified in `Erdos313.coprime6_k26_lt_one` and `verify_313.py`). Thus $k \ge 27$, and $m \ge \prod_{i=3}^{29} p_i$. $\square$

---

## How to Verify

```bash
python verify_313.py
cd ../lean && lake build
```
