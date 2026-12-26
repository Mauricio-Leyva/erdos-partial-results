# Erdős #1156 — Exact $(n-2)$-Chromatic Formula, All-$n$ Upper-Tail Log-Concavity, and $M$-Modal Concentration Bridge for $G(n, 1/2)$

## Problem Statement

Let $G(n, 1/2)$ be the uniform random labelled simple graph on $[n] = \{1, \dots, n\}$, and let
$$a_{n, k} := \#\bigl\{G \text{ on } [n] : \chi(G) = k\bigr\}, \qquad p_n(k) := \mathbb{P}\bigl(\chi(G(n, 1/2)) = k\bigr) = \frac{a_{n, k}}{2^{\binom{n}{2}}}.$$
**Erdős Problem #1156** (Alon–Spencer [AlSp92]) asks:
- **Part 1:** Does there exist a constant $C$ such that $\chi(G(n, 1/2))$ is almost surely concentrated on at most $C$ values (not necessarily consecutive)?
- **Part 2:** Does there exist $\omega(n) \to \infty$ sufficiently slowly such that no interval of length $\omega(n)$ carries probability $\ge 1/2$?

Both parts remain **open**.

### Prior Baseline (Explicitly Not Re-Claimed)

- **Literature:** Shamir–Spencer (1987), Bollobás (1988), Alon / Scott (`arXiv:0806.0178`), Heckel (JAMS 2021), Heckel–Riordan (JLMS 2023, `arXiv:2103.14014`, Theorem 5: any sequence of intervals with $\mathbb{P}(\chi \in [s_n, t_n]) \to 1$ has width $t_n - s_n > n^c$ for infinitely many $n$, for every $c < 1/2$), Heckel–Panagiotou (`arXiv:2306.07253`), and Surya–Warnke (EJC 2024).
- **Working report (`erdosproblemaday.com/report/1156`):** Computed exact rows for $n \le 7$ (noting log-concavity for $n \le 7$) and the $n = 8$ prefix $(a_{8,1}, a_{8,2}, a_{8,3})$, proved two all-$n$ tail formulas ($a_{n,2}$ and $a_{n,n-1} = n(2^{n-1} - 1) - \binom{n}{2}$), and proved the unimodality bridge ($M = 1$) for Part 1 modulo Heckel–Riordan Theorem 5.

We extend `/report/1156` in three concrete directions:
1. An **exact all-$n$ closed-form formula for $a_{n, n-2}$** ($n \ge 4$) via complete classification of $\{K_4, K_3 + K_2, 3K_2\}$-free complements (giving $a_{8,6} = 201{,}824$, $a_{9,7} = 1{,}098{,}876$, $a_{10,8} = 5{,}671{,}794$, etc.).
2. **Unconditional all-$n$ factor-of-4 log-concavity** at the upper tail: $a_{n, n-1}^2 > 4\, a_{n, n-2}\, a_{n, n}$ for every $n \ge 4$, with exact limit $4$ (formalized end-to-end in pure Lean 4).
3. A **general $M$-modal sliding-interval theorem** (formalized end-to-end in pure Lean 4, strictly generalizing `/report/1156`'s unimodality bridge from $M = 1$ to arbitrary $M \ge 1$ unimodal blocks).

---

## Theorem 1 (Exact All-$n$ Closed-Form Formula for $a_{n, n-2}$)

**Status:** Unconditional elementary-rigorous; algebraic simplification and exact values $n = 4\dots 10$ kernel-checked in `lean/Erdos1156.lean` (`a_n_n2_piece_sum_eq`, `a_n_n2_4`..`a_n_n2_10`); exhaustively verified against all $2^{\binom{n}{2}}$ graphs for $n = 4, 5, 6$ in `verify_1156.py` and matched against `/report/1156` at $n = 7$.

For every integer $n \ge 4$, the number of labelled simple graphs $G$ on $[n]$ with $\chi(G) = n - 2$ is
$$a_{n, n-2} = n(n - 1) 4^{n - 2} - n^2(n - 1) 2^{n - 2} + 12\binom{n}{5} + 7\binom{n}{3} + 2\binom{n}{2}. \tag{1}$$

### Proof

A graph $G$ on $[n]$ satisfies $\chi(G) \le n - 3$ if and only if $[n]$ can be partitioned into $n - 3$ independent sets of $G$, i.e., $n - 3$ cliques of the complement $H := \overline{G}$. The only integer partitions of $n$ into $n - 3$ parts have non-singleton parts $(4)$, $(3, 2)$, or $(2, 2, 2)$. Hence
$$\chi(G) \ge n - 2 \iff H = \overline{G} \text{ is } \{K_4,\, K_3 + K_2,\, 3K_2\}\text{-free}.$$
Similarly, $\chi(G) \ge n - 1 \iff H$ is $\{K_3, 2K_2\}$-free (empty graph + stars, counted by $1 + a_{n, n-1}$). Thus $a_{n, n-2}$ counts all $\{K_4, K_3 + K_2, 3K_2\}$-free graphs $H$ on $[n]$ having matching number $\nu(H) = 2$ or an isolated triangle ($\nu(H) = 1$ with a $K_3$).

We partition all such graphs $H$ into disjoint structural classes:

1. **Triangle-free with $\nu(H) = 2$ containing an odd cycle:** Since $H$ is triangle-free and $3K_2$-free, any odd cycle must be a $C_5$ (any $C_{2k+1}$ with $k \ge 3$ contains a $3K_2$). Moreover, no edge can leave or be disjoint from $C_5$ (attaching an edge $xv$ to $C_5$ yields a $3K_2$ with the $2$-matching of $C_5 - v$; a disjoint edge also yields $3K_2$). Hence $H$ is an isolated $C_5$ plus $n - 5$ isolated vertices:
   $$N_{C_5} = 12\binom{n}{5}.$$

2. **Triangle-free with $\nu(H) = 2$ and no odd cycle (bipartite):** By König's theorem, $\tau(H) = \nu(H) = 2$, so $H$ has a vertex cover $\{u, v\}$ of size $2$.
   - *Subcase 2a (some $2$-cover $\{u, v\}$ is an edge $uv \in E(H)$):* Because $H$ is triangle-free, each of the $n - 2$ vertices outside $\{u, v\}$ attaches to $\varnothing, \{u\},$ or $\{v\}$ ($3^{n-2}$ choices). Excluding $\tau(H) \le 1$ (either $u$ or $v$ has no outside neighbor) leaves $3^{n-2} - 2 \cdot 2^{n-2} + 1$. For any such graph, $\{u, v\}$ is the **unique** $2$-cover inducing an edge (every other edge joins $\{u, v\}$ to $[n]\setminus\{u, v\}$ and cannot cover all edges incident to both $u$ and $v$). Total:
     $$N_{2a} = \binom{n}{2}\bigl(3^{n-2} - 2^{n-1} + 1\bigr).$$
   - *Subcase 2b (no $2$-cover induces an edge):* For a fixed non-edge $\{u, v\}$, each outside vertex has $4$ attachment choices ($\varnothing, \{u\}, \{v\}, \{u, v\}$). Excluding $\tau(H) \le 1$ ($2 \cdot 2^{n-2} - 1$) and $P_3 = u\text{-}w\text{-}v$ ($n - 2$ graphs with $\nu = 1$) gives $\binom{n}{2}(4^{n-2} - 2^{n-1} + 1 - (n - 2))$. Subtracting exact multiplicities of graphs with multiple $2$-covers (or also counted in 2a):
     - $2K_2$: $3\binom{n}{4}$ graphs, each has $4$ non-edge $2$-covers $\implies$ subtract $9\binom{n}{4}$;
     - $P_4$: $12\binom{n}{4}$ graphs, each counted once in 2a and twice in 2b $\implies$ subtract $24\binom{n}{4}$;
     - $C_4$: $3\binom{n}{4}$ graphs, each has $2$ non-edge $2$-covers $\implies$ subtract $3\binom{n}{4}$;
     - $K_{1,r} + K_2$ ($r \ge 2$): $\binom{n}{2}(n-2)(2^{n-3} - n + 2)$ graphs, each has $2$ non-edge $2$-covers $\implies$ subtract once;
     - $K_{1,r}$ ($r \ge 3$) with a single pendant edge attached to one leaf: $n(n-1)(n-2)(2^{n-3} - n + 2)$ graphs, each counted once in 2a and once in 2b $\implies$ subtract once.
     (No other bipartite graph with $\nu = \tau = 2$ has two distinct $2$-covers.)

3. **Contains a unique triangle $T = \{a, b, c\}$:** Because $H$ is $(K_3 + K_2)$-free, every edge meets $T$; because $T$ is the **unique** triangle, every vertex outside $T$ has at most $1$ neighbor in $T$. Thus outside edges partition into stars at $a, b, c$, and $H$ avoids $3K_2$ if and only if at least one vertex of $T$ has $0$ outside neighbors. By inclusion-exclusion:
   $$N_{\text{1-tri}} = \binom{n}{3}\bigl(3 \cdot 3^{n-3} - 3 \cdot 2^{n-3} + 1\bigr) = \binom{n}{3}\bigl(3^{n-2} - 3 \cdot 2^{n-3} + 1\bigr).$$

4. **Contains $\ge 2$ triangles:** If $T_1, T_2$ are distinct triangles, $(K_3 + K_2)$-freeness forbids $|T_1 \cap T_2| \le 1$, so $|T_1 \cap T_2| = 2$, say $T_1 = \{a, b, c\}$ and $T_2 = \{a, b, d\}$. Because every edge meets both $T_1$ and $T_2$, and $cd \notin E(H)$ by $K_4$-freeness, $\{a, b\}$ is a vertex cover of $H$ with $ab \in E(H)$, and $ab$ is uniquely determined as the common edge of all triangles. Counting graphs with edge $ab$, vertex cover $\{a, b\}$, and $\ge 2$ common neighbors of $a, b$ gives:
   $$N_{\ge 2\text{-tri}} = \binom{n}{2}\bigl(4^{n-2} - 3^{n-2} - (n - 2) 3^{n-3}\bigr).$$

Summing all pieces, the $3^{n-2}$ and $3^{n-3}$ terms cancel identically via $\binom{n}{3} 3^{n-2} = \binom{n}{2}(n-2)3^{n-3}$, and the $\binom{n}{4}$ terms cancel identically via $9\binom{n}{3}(n-2) = 36\binom{n}{4} + 9\binom{n}{3}$ (verified algebraically for all $n \ge 4$ in `Erdos1156.a_n_n2_piece_sum_eq`), yielding (1). $\square$

### Exact Values ($n = 4 \dots 10$)

| $n$ | $a_{n, n-2}$ | $a_{n, n-1}$ | $a_{n, n}$ | $a_{n, n-1}^2 / (a_{n, n-2} a_{n, n})$ |
|---:|---:|---:|---:|---:|
| 4 | 40 | 22 | 1 | 12.1000 |
| 5 | 582 | 65 | 1 | 7.2595 |
| 6 | 5,042 | 171 | 1 | 5.7995 |
| 7 | 34,139 | 420 | 1 | 5.1671 |
| **8** | **201,824** | **988** | **1** | **4.8366** |
| **9** | **1,098,876** | **2,259** | **1** | **4.6439** |
| **10** | **5,671,794** | **5,065** | **1** | **4.5231** |

---

## Theorem 2 (All-$n$ Factor-of-4 Upper-Tail Log-Concavity)

**Status:** Unconditional, **fully formalized end-to-end in pure Lean 4** (`Erdos1156.upper_tail_log_concave_factor4` in `lean/Erdos1156.lean`).

For every integer $n \ge 4$,
$$a_{n, n-1}^2 > 4\, a_{n, n-2}\, a_{n, n}, \qquad \text{and} \qquad \lim_{n \to \infty} \frac{a_{n, n-1}^2}{a_{n, n-2}\, a_{n, n}} = 4. \tag{2}$$

### Proof

For $n \in \{4, 5, 6, 7\}$, (2) holds by direct evaluation (table above). For $n \ge 8$, write $B := n + \binom{n}{2} = \frac{n(n+1)}{2}$, so $a_{n, n-1} = n \cdot 2^{n-1} - B$ and
$$a_{n, n-1}^2 = n^2 4^{n-1} - 2 B n \cdot 2^{n-1} + B^2.$$
Meanwhile, $4 a_{n, n-2} = n(n - 1) 4^{n-1} - 4 n^2(n - 1) 2^{n-2} + 48\binom{n}{5} + 28\binom{n}{3} + 8\binom{n}{2}$. Since $2 B n \cdot 2^{n-1} = n^2(n+1) 2^{n-1} \le 2 n^2(n-1) 2^{n-1} = 4 n^2(n-1) 2^{n-2}$ (as $n + 1 \le 2(n - 1)$ for $n \ge 3$), subtracting gives
$$a_{n, n-1}^2 - 4 a_{n, n-2} \ge n \cdot 4^{n-1} - \left(48\binom{n}{5} + 28\binom{n}{3} + 8\binom{n}{2}\right) \ge n\bigl(4^{n-1} - (n^4 + 5n^2 + 4n)\bigr) > 0,$$
where $n^4 + 5n^2 + 4n < 4^{n-1}$ holds for all $n \ge 8$ by induction (`pow4_beats_quartic`). Dividing $a_{n,n-1}^2 \sim n^2 4^{n-1}$ by $a_{n,n-2} \sim n^2 4^{n-2}$ gives the exact limit $4$. $\square$

---

## Theorem 3 (General $M$-Modal Sliding-Interval Theorem)

**Status:** Unconditional, **fully formalized end-to-end in pure Lean 4** (`Erdos1156.unimodal_sliding_interval` and `Erdos1156.m_modal_sliding_interval` in `lean/Erdos1156.lean`).

Let $p : \mathbb{N} \to \mathbb{N}$ be any discrete weight function and suppose $B_1, \dots, B_M$ ($M \ge 1$) are intervals on each of which $p$ is unimodal. Then for every finite set $S \subseteq \bigcup_{j=1}^M B_j$ of size $|S| \le C$, there exists a **single consecutive interval** $I$ of length $|I| \le C$ such that
$$\sum_{k \in S} p(k) \le M \sum_{k \in I} p(k). \tag{3}$$

### Proof

First consider $M = 1$ (a single unimodal interval $[a, b]$ with peak $m \in [a, b]$). Sort $S$ in strictly increasing order and split it into $S_L := \{x \in S : x \le m\}$ (size $c_L$) and $S_R := \{x \in S : x > m\}$ (size $c_R$, $c_L + c_R = |S|$). Sliding $S_L$ right into $[m + 1 - c_L, m]$ weakly increases every $p(x)$ by monotonicity on $[a, m]$; sliding $S_R$ left into $[m + 1, m + c_R]$ weakly increases every $p(x)$ by anti-monotonicity on $[m, b]$. The union $[m + 1 - c_L, m + c_R] \subseteq [a, b]$ is a single consecutive interval of length $c_L + c_R = |S|$ with $\sum_{k \in S} p(k) \le \sum_{k \in I} p(k)$.

For general $M \ge 1$, partition $S$ into disjoint subsets $S_j \subseteq B_j$ ($1 \le j \le M$). Applying the $M = 1$ lemma to each $S_j$ yields consecutive intervals $I_j \subseteq B_j$ of length $|S_j| \le |S| \le C$ with $\sum_{k \in S_j} p(k) \le \sum_{k \in I_j} p(k)$. Choosing $j^*$ maximizing $\sum_{k \in I_j} p(k)$ gives $\sum_{k \in S} p(k) \le M \sum_{k \in I_{j^*}} p(k)$. $\square$

### Consequence for Erdős #1156

- At $M = 1$, Theorem 3 yields a machine-checked pure Lean 4 proof of `/report/1156`'s unimodality bridge: any $C$-point $(1-\varepsilon)$-mass set slides into a single consecutive interval of length $C$, contradicting Heckel–Riordan Theorem 5 (2023) if $p_n$ is eventually unimodal.
- For general $M \ge 1$, Theorem 3 links Part 1 directly to the fixed-window concentration function $Q_n(R) := \sup_{x \in \mathbb{R}} \mathbb{P}(|\chi(G(n,1/2)) - x| < R)$ of Part 2: if $p_n$ is eventually $M$-modal and $\liminf_{n \to \infty} Q_n(C) < 1/M$ (in particular, if $Q_n(R) \to 0$ for every fixed $R$), then Part 1 fails for that $C$.

---

## How to Verify

```bash
python verify_1156.py
cd ../lean && lake build
```
