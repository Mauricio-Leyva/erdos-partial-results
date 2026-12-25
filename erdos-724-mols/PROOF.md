# Erdős #724 — Abelian Difference-Matrix Parity Obstruction, MacNeish Threshold, and Non-Plane Upper Bounds

## Problem Statement

Let $f(n)$ denote the maximum number of mutually orthogonal Latin squares (MOLS) of order $n$. Erdős Problem #724 asks whether
$$f(n) \gg n^{1/2}$$
for all sufficiently large $n$.

The problem remains **open**. The best published polynomial lower bound cited in `erdosproblemaday.com/report/724` is Lu (1985): $f(n) \ge n^{10/143} - 2$. That working report also verified Abel–Janiszczak–Staszewski's $(108, 10, 1)$-difference matrix ($f(108) \ge 9$) and ruled out an $11$th row in its $3^2$-equivariant family.

We prove three self-contained structural results on difference-matrix constructions, the MacNeish threshold, and upper bounds on $f(n)$.

---

## Theorem 1 (Exact Cyclic Sylow-$2$ Obstruction for Abelian Difference Matrices)

**Status:** Unconditional elementary-rigorous (classical Hall–Paige/Jungnickel obstruction, proved completely from scratch with explicit sharpness witness).

Let $G$ be a finite abelian group of order $n$, written additively, and set $s(G) := \sum_{g \in G} g$.
1. $s(G) = 0$ if and only if either $n$ is odd or the Sylow $2$-subgroup of $G$ is **non-cyclic**. Otherwise $s(G) = t$, the unique element of order $2$ in $G$.
2. If $G$ has a **nontrivial cyclic** Sylow $2$-subgroup (in particular, for **every** abelian group of order $n \equiv 2 \pmod{4}$), then $G$ admits **no** $(n, k, 1)$-difference matrix for any $k \ge 3$.

*(Consequently, difference matrices over abelian groups can never prove $f(n) \ge 2$ for any order $n \equiv 2 \pmod{4}$. Conversely, the group $\mathbb{Z}_2^2 \times \mathbb{Z}_3^3$ used in `report/724`'s $(108, 10, 1)$-DM has non-cyclic Sylow $2$-subgroup $\mathbb{Z}_2^2$, and `verify_724.py` constructs and checks an explicit $(12, 3, 1)$-DM and pair of MOLS of order $12$ over $\mathbb{Z}_2^2 \times \mathbb{Z}_3$.)*

### Proof

**(1)** In any finite abelian group $G$, elements of order $> 2$ partition into pairs $\{g, -g\}$ whose sums vanish, and $0$ contributes $0$. Thus $s(G) = \sum_{e \in E} e$, where $E = \{g \in G : 2g = 0\} \cong \mathbb{F}_2^r$ is the $2$-torsion subgroup.
- If $n$ is odd, $r = 0$, so $s(G) = 0$.
- If the Sylow $2$-subgroup is cyclic, then $r = 1$, so $E = \{0, t\}$ and $s(G) = t \ne 0$.
- If the Sylow $2$-subgroup is non-cyclic, then $r \ge 2$, and each coordinate in $\mathbb{F}_2^r$ equals $1$ in exactly $2^{r-1}$ (even) elements, so $s(G) = 0$.

**(2)** Deleting rows from an $(n, k, 1)$-DM ($k \ge 3$) gives an $(n, 3, 1)$-DM with rows $(a_c), (b_c), (d_c)$ ($1 \le c \le n$). Each cyclic difference vector $(b_c - a_c)$, $(d_c - b_c)$, $(a_c - d_c)$ is a bijection onto $G$, so summing all three across $c = 1, \dots, n$ yields
$$s(G) + s(G) + s(G) = 3t = t \ne 0$$
(since $2t = 0$). Yet for each fixed $c$, $(b_c - a_c) + (d_c - b_c) + (a_c - d_c) = 0$ identically, so the total sum is $0$ — a contradiction. $\square$

---

## Theorem 2 (Exact Characterization of When MacNeish Reaches $\sqrt{n}$)

**Status:** Unconditional elementary-rigorous.

Let $M(n) := \min_{p^a \parallel n} (p^a - 1)$ be the MacNeish lower bound on $f(n)$. For every integer $n \ge 4$:
$$M(n) \ge \sqrt{n} \iff n \text{ is a prime power.}$$
Moreover, whenever $n$ is **not** a prime power, $M(n) < \sqrt{n} - 1$.

### Proof

If $n = p^a \ge 4$ is a prime power, then $M(n) = n - 1 \ge \sqrt{n}$ (since $(n-1)^2 - n = n^2 - 3n + 1 \ge 5 > 0$). Conversely, if $n$ has at least two distinct prime factors, let $p^a \parallel n$ be the smallest prime-power factor in its factorization. Then the remaining cofactor satisfies $n / p^a > p^a$, so $n > p^{2a}$, i.e., $M(n) + 1 = p^a < \sqrt{n}$. $\square$

---

## Theorem 3 (Non-Plane Upper Bound $f(n) \le n - 3$ on Infinite Orders)

**Status:** Rigorous modulo Bruck–Ryser (1949) for $f(n) \le n - 3$ (and Shrikhande 1961 for the stronger $f(n) \le n - 4$ when $n > 4$).

For every integer $n \ge 2$ with $n \equiv 1$ or $2 \pmod{4}$ that is **not** a sum of two squares,
$$f(n) \le n - 3,$$
and for $n > 4$ we in fact have $f(n) \le n - 4$.

### Proof

By the Bruck–Ryser theorem (1949), no projective plane of order $n$ exists when $n \equiv 1, 2 \pmod{4}$ and $n$ is not a sum of two squares. A complete set of $n - 1$ MOLS of order $n$ is equivalent to a projective plane of order $n$, so $f(n) \le n - 2$. Moreover, any set of $n - 2$ MOLS (deficiency $d = 1$) extends trivially to a complete set of $n - 1$ MOLS by adding the unique missing parallel class, giving $f(n) \le n - 3$. Finally, by Shrikhande's deficiency-$2$ completion theorem (1961; *Sankhyā* Ser. A 23, 115–116), for $n > 4$ any set of $n - 3$ MOLS ($d = 2$) also extends to a complete set of $n - 1$ MOLS, yielding $f(n) \le n - 4$.

`verify_724.py` certifies all $20$ such orders in $(4, 100]$:
$$6, 14, 21, 22, 30, 33, 38, 42, 46, 54, 57, 62, 66, 69, 70, 77, 78, 86, 93, 94.$$
$\square$

---

## How to Verify

```bash
python verify_724.py
```

Pure Python 3 (`stdlib` only), runs in under 0.1 seconds.
