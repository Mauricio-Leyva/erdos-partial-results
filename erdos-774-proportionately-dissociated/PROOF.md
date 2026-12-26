# Erdős #774 — Sharpened Greedy Bound and Exact Variance Scale Lower Bound for Proportionately Dissociated Sets

## Problem Statement

A subset $D \subset \mathbb{N}$ is **dissociated** if all finite subset sums of $D$ are distinct (equivalently, $D$ admits no nonzero relation with coefficients in $\{-1, 0, 1\}$). A set $A \subset \mathbb{N}$ is **proportionately dissociated** if there exists a global constant $\delta > 0$ such that every finite subset $B \subseteq A$ contains a dissociated subset of size at least $\delta |B|$.

Erdős Problem #774 (Alon–Erdős 1985, building on Pisier 1983) asks whether every infinite proportionately dissociated set is a finite union of dissociated sets.

### Prior Literature Context (Honest Attribution)

- **Finite obstruction framework:** `erdosproblemaday.com/report/774` proved (modulo de Bruijn–Erdős compactness) equivalence with $C(\delta) := \sup\{\chi_d(F) : \rho(F) \ge \delta\} < \infty$ for every $\delta > 0$, and verified an exact table up to $15$ points.
- **Distinct subset-sum scale bounds (Erdős–Moser 1956, Dubroff–Fox–Xu 2021):** The trivial pigeonhole bound $2^d - 1 \le d \cdot \max D$ has been superseded since Erdős–Moser (1956) proved $\max D \gg 2^d / \sqrt{d}$ via the second-moment method; Dubroff, Fox, and Xu (*SIAM J. Discrete Math.*, 2021) obtained the best known constant $\max D \ge \bigl(\sqrt{2/\pi} - o(1)\bigr) 2^d / \sqrt{d}$.
- **Greedy set-cover coloring:** The logarithmic upper bound $\chi_d(F) \le O(\delta^{-1} \ln |F|)$ is the standard greedy hitting-set bound for any hereditary family with $\alpha(B) \ge \delta |B|$.
- **Recent unrefereed preprint:** A December 2026 Zenodo preprint by Yi Yu (*Erdős Problem #774: Every proportionately dissociated set is a finite union of dissociated sets*) claims a full affirmative resolution of #774 (not yet peer-reviewed).

Accordingly, we sharpen both quantitative bounds (removing a spurious $+1$ in Theorem 1 and upgrading Theorem 2 from $2^d / d$ to the exact discrete variance bound $4^d - 1 \le 3 \sum_{a \in D} a^2$) and formalize **both** the greedy arithmetic AND the zero-hypothesis proofs of pigeonhole and the Erdős–Moser variance bound directly from `IsDissociated` in pure Lean 4 (`lean/Erdos774.lean`).

---

## Theorem 1 (Sharpened Greedy Upper Bound on $\chi_d(F)$ and Minimum Counterexample Size)

**Status:** Unconditional elementary-rigorous (scaled integer recurrence and strict zero-remainder threshold formalized in `lean/Erdos774.lean`: `greedy_step_scaled`, `greedy_iter_scaled`, `greedy_zero_of_lt`).

Let $F \subset \mathbb{N}$ be a finite nonempty set with $\rho(F) \ge \delta \in (0, 1)$, where
$$\alpha(F) := \max\{|D| : D \subseteq F \text{ dissociated}\}, \qquad \rho(F) := \min_{\varnothing \ne B \subseteq F} \frac{\alpha(B)}{|B|}, \qquad \chi_d(F) := \min\{r : F \text{ is a union of } r \text{ dissociated sets}\}.$$
Then
$$\chi_d(F) \le \left\lfloor \frac{\ln |F|}{\ln\bigl(1 / (1 - \delta)\bigr)} \right\rfloor + 1 \le \frac{\ln |F|}{\delta} + 1. \tag{1}$$
Equivalently, any finite set $F$ with $\rho(F) \ge \delta$ and $\chi_d(F) \ge t$ ($t \ge 1$) must satisfy
$$|F| \ge (1 - \delta)^{-(t - 1)} \ge e^{\delta(t - 1)}. \tag{2}$$

### Proof

Construct dissociated sets $D_1, D_2, \dots$ greedily: set $F_0 := F$, and for each $i \ge 0$, if $F_i \ne \varnothing$ pick a dissociated subset $D_{i+1} \subseteq F_i$ of size $|D_{i+1}| = \alpha(F_i) \ge \delta |F_i|$ and set $F_{i+1} := F_i \setminus D_{i+1}$ (if $F_i = \varnothing$, set $F_{i+1} := \varnothing$). Then $|F_{i+1}| \le (1 - \delta)|F_i|$, so by induction $|F_r| \le (1 - \delta)^r |F|$ for every $r \ge 0$.

Set $r := \lfloor \ln|F| / \ln(1/(1-\delta)) \rfloor + 1$. Then $r > \ln|F| / \ln(1/(1-\delta))$, hence $(1 - \delta)^r |F| < 1$. Because $|F_r| \in \mathbb{N}$, this forces $|F_r| = 0$ (`greedy_zero_of_lt` in `lean/Erdos774.lean`), so $\chi_d(F) \le r$, proving the first inequality of (1). Since $1 - \delta \le e^{-\delta}$ gives $\ln(1/(1-\delta)) \ge \delta$, the second inequality of (1) follows immediately. Inequality (2) is the exact contrapositive at $r = t - 1$. $\square$

---

## Theorem 2 (Exact Variance Scale Lower Bound on $\max F$)

**Status:** Unconditional, fully formalized end-to-end directly from `IsDissociated` in pure Lean 4 (`dissociated_sum_bound`, `dissociated_max_bound`, `dissociated_sumSq_bound`, `dissociated_max_sq_bound` in `lean/Erdos774.lean`).

Let $D \subset \mathbb{N}$ be any finite dissociated set of size $d := |D| \ge 1$ with $M := \max D$. Then:
1. *(Pigeonhole)* $2^d - 1 \le \sum_{a \in D} a \le d \cdot M$.
2. *(Exact discrete variance — Erdős–Moser order $2^d/\sqrt{d}$)*
   $$\sum_{a \in D} a^2 \ge \frac{4^d - 1}{3}, \qquad \text{hence} \qquad M \ge \sqrt{\frac{4^d - 1}{3 d}}. \tag{3}$$
   *(Equality holds in $\sum_{a \in D} a^2 = (4^d - 1)/3$ for every power-of-2 set $D = \{1, 2, 4, \dots, 2^{d-1}\}$.)*
3. Consequently, for any finite nonempty $F \subset \mathbb{N}_{>0}$ with $\rho(F) \ge \delta > 0$, setting $d_0 := \lceil \delta |F| \rceil \ge 1$,
   $$\max F \ge \sqrt{\frac{4^{d_0} - 1}{3 d_0}} \ge \frac{2^{\delta |F|}}{\sqrt{3 \lceil \delta |F| \rceil}} \sqrt{1 - 4^{-d_0}}. \tag{4}$$

### Proof

Let $S := \{s_1 < s_2 < \cdots < s_N\}$ be the sorted list of all $N := 2^d$ distinct subset sums of $D$.

**(1)** Since $0 = s_1 < s_2 < \cdots < s_N = \sum_{a \in D} a$, we have $2^d - 1 = N - 1 \le \sum_{a \in D} a \le d \cdot M$.

**(2)** Let $Q(S) := N \sum_{j=1}^{N} s_j^2 - \bigl(\sum_{j=1}^{N} s_j\bigr)^2$. On the one hand, adding an element $a$ to a set with subset sums $S_0$ (of size $N_0$) yields $S_0 \sqcup (S_0 + a)$ with $Q(S_0 \sqcup (S_0 + a)) = 4 Q(S_0) + N_0^2 a^2$, so induction on $d$ gives the exact identity
$$4 Q(S) = 4^d \sum_{a \in D} a^2.$$
On the other hand, by Lagrange's identity $Q(S) = \sum_{1 \le i < j \le N} (s_j - s_i)^2$. Because $s_1 < s_2 < \cdots < s_N$ are strictly increasing integers, $s_j - s_i \ge j - i$ for all $1 \le i < j \le N$, so
$$12 Q(S) = 12 \sum_{1 \le i < j \le N} (s_j - s_i)^2 \ge 12 \sum_{1 \le i < j \le N} (j - i)^2 = N^2 (N^2 - 1) = 4^d (4^d - 1).$$
Combining both relations gives $3 \cdot 4^d \sum_{a \in D} a^2 = 12 Q(S) \ge 4^d (4^d - 1)$. Dividing by $4^d > 0$ yields $3 \sum_{a \in D} a^2 \ge 4^d - 1$. Bounding $\sum_{a \in D} a^2 \le d M^2$ gives $4^d - 1 \le 3 d M^2$.

**(3)** Pick a maximum dissociated subset $D \subseteq F$ of size $d = \alpha(F) \ge \lceil \delta |F| \rceil = d_0$. Since $d \mapsto (4^d - 1)/(3d)$ is strictly increasing for $d \ge 1$, $(\max F)^2 \ge (\max D)^2 \ge (4^d - 1)/(3d) \ge (4^{d_0} - 1)/(3d_0)$. $\square$

---

## Note on $0 \notin F$

If $0 \in F$, then $B = \{0\}$ has no nonempty dissociated subset ($\sum_{x \in \varnothing} x = 0 = \sum_{x \in \{0\}} x$), so $\alpha(\{0\}) = 0$ and $\rho(F) = 0$. Hence $\rho(F) > 0$ implies $0 \notin F$.

## How to Verify

```bash
python verify_774.py
cd ../lean && lake build
```
