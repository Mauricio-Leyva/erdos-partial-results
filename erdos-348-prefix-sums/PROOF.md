# When do all long prefixes of a complete sequence fill their central intervals?

## Scope and attribution

Jesse Geneson [1, Theorem 1] answers [Erdős problem 348](https://erdosproblemaday.com/problem/348). The classification in §5 is his. His Theorem 2 shows that a complete nondecreasing sequence of positive integers fills its central prefix intervals if its prefix slack tends to infinity.

We give an exact criterion in §1 and a sharp uniform margin in §4. Our proof adapts the cut and missing-sum arguments in [1, §4]. We track just two missing sums and replace divergent slack by the exclusion of a finite set. The [Lean file](../lean/Erdos348.lean) proves the equivalence and the sufficient margin for arbitrary sequences under the stated hypotheses. Section 6 gives a sparse-pair extension of [1, Proposition 5] with a [separate Lean proof](../lean/Erdos348Sparse.lean). The examples, sharpness construction and account of the classification in §5 are written proofs. We make no claim of priority.

## 1. Statement

Let $0<a_1\le a_2\le\cdots$ be integers. Write $S_j=\sum_{i=1}^j a_i$, $S_0=0$, and let $P_j$ be the set of subset sums of the first $j$ terms, including zero. Each index can be used once. Put $P=\bigcup_j P_j$. Assume **completeness** at a fixed integer $T\ge 0$, meaning that every integer at least $T$ belongs to $P$. Intervals below are integer intervals.

Let

$$
H=\mathbb Z_{\ge0}\setminus P,\qquad
H+H=\{e+f:e,f\in H\},\qquad
\delta_j=S_j-a_{j+1}.
$$

The two holes in a sum may coincide. Every hole lies strictly between zero and $T$.

**Theorem.** The following are equivalent.

1. For every sufficiently large $N$, we have $[T,S_N-T]\subseteq P_N$.
2. For every sufficiently large $j$, we have $\delta_j\notin H+H$.

In Lean the sequence starts at index zero. The term just after the first $j$ terms is `a j`. The definition `avoids` rules out $S_j=a_{j+1}+e+f$ to avoid truncation of subtraction on natural numbers.

**Necessity.** Suppose $\delta_j=e+f$ for $e,f\in H$. The sum $x=S_j-e=a_{j+1}+f$ is absent from $P_{j+1}$. A representation omitting the new term would represent $e$ by complementation in the first $j$ terms. A representation using it would represent $f$. If this happens infinitely often, then along these indices $a_{j+1}=S_j-e-f\to\infty$ since $H$ is finite. Both $x$ and $S_{j+1}-x=a_{j+1}+e$ tend to infinity. This contradicts 1.

## 2. Cuts and pairs of missing sums

Assume 2. For a bounded sequence let $B$ bound all terms. Choose a prefix of length $l$ representing $[T,T+B]$. For $n\ge l$, the interval $[T,T+B+S_n-S_l]$ lies in $P_n$ by adjoining one term at a time. Each interval overlaps its translate by the next term. Reflection about $S_n/2$ covers the rest of the central interval once $S_n\ge2S_l$. Henceforth $a_j\to\infty$.

**Localizing a missing sum.** Let $x\in[T,S_N-T]\setminus P_N$. Take the least positive $i\le N$ such that $S_i\ge x+T$. If $T=0$, the possibility $x=0$ is excluded since $0\in P_N$. We have $T\le S_i-x<T+a_i$. If $S_i-x<a_i$, its global representation would use only terms preceding $i$, and complementation in the first $i$ terms would give $x$. Consequently $x=S_j-e$ for $j=i-1<N$ and $0\le e<T$. As $x\to\infty$, necessarily $j\to\infty$. A fixed prefix already represents all globally representable numbers below $T$. Thus for large $x$, $e$ must lie in $H$ by complementation at $j$.

In particular, two missing central sums tending to infinity in the same prefixes and differing by at most $2T$ share a cut $j$ eventually. Their cut totals differ by at most $3T$, whereas the increments of $S_j$ tend to infinity.

**Extremal choice.** Suppose 1 fails. Missing central sums along arbitrarily long prefixes satisfy $x\ge a_{N+1}$ since they are globally representable. Hence the localization applies. Call a pair $e\le f$ in $H$ recurrent if there are arbitrarily large cuts $j$ with some $N>j$ for which

$$
S_j-e,\ S_j-f\notin P_N.
$$

At least one recurrent pair exists by taking the same missing sum twice and using finiteness of $H$. Choose one maximizing $f-e$, and among ties maximizing $e$. Any pair of larger width, or equal width and larger first entry, is impossible at all sufficiently large cuts by finiteness. Throughout, one may pass to a subsequence on which any pair of labels from $H$ is fixed.

**Retreat.** At a witnessing cut write $a=a_{j+1}$. For $z=e$ or $f$, $S_j-z$ is large and globally representable, so it is at least $a_{N+1}\ge a$. Thus $w=S_j-z-a$ is nonnegative and absent from $P_j$. Crucially, $w\to\infty$. Otherwise some fixed $w$ would be absent from arbitrarily long prefixes, making $w\in H$ and $\delta_j=z+w\in H+H$ infinitely often. This is the step where condition 2 replaces the divergence hypothesis in [1].

**Next larger value.** Let $b$ be the first term value strictly larger than $a$ after the cut, possibly beyond $N$. For large cuts, $b-a\le e$. Indeed, if $b>a+e$, a global representation of $a+e\ge T$ cannot use $a$ since $e\in H$, or any larger term by choice of $b$. Complement it in the first $j$ terms and add $a_{j+1}$. This represents $S_j-e$ in $P_N$, a contradiction.

## 3. Sufficiency

At a recurrent pair of maximal width, the block $a_{j+1},\ldots,a_N$ must eventually be constant. Otherwise, for arbitrarily large cuts its first larger value $b$ is available. Then

$$
S_j-f-b,\qquad S_j-e-a
$$

are both absent from $P_j$. Their difference is $(f-e)+(b-a)>f-e$ and at most $2T$. The smaller tends to infinity by retreat and $b-a\le e$. The larger is at most $S_j-T$ eventually. Localization gives a common earlier cut tending to infinity, contradicting maximal width.

We may arrange $a_j<a_{j+1}=a$ for our chosen pair. If the run of copies of $a$ begins at $p+1\le j$, any representation of $S_p-z$ in $P_{p+1}$ could be augmented by the $j-p$ copies at indices $p+2,\ldots,j+1$ to represent $S_j-z$. Thus $(p,p+1)$ is also a witness. These new cuts tend to infinity because $a\to\infty$.

Subtract $a$ from both missing sums. By retreat and localization there is a common cut $\ell<j$ tending to infinity with

$$
S_j-e-a=S_\ell-u,\qquad S_j-f-a=S_\ell-v.
$$

After passing to a subsequence, $(u,v)$ is recurrent with witnesses $(\ell,j)$ and $v-u=f-e$. Its intervening block is therefore constant, say $a_{\ell+1}=\cdots=a_j=c<a$. With $q=j-\ell$ we get $u=e+a-qc$. The next larger value after $c$ is $a$, so $a-c\le u=e+a-qc$. This implies $(q-1)c\le e$. Since $c\to\infty$, eventually $q=1$, giving $u=e+a-c>e$. This contradicts the tie-break and proves sufficiency.

In the Lean proof, `extremal` gives a uniform cutoff for both comparisons. The lemma `transfer` handles both subtractions. The proof `unbounded` applies the width comparison at the earlier cut directly, avoiding explicit subsequences.

## 4. Optimal uniform margin

**Corollary.** It suffices that $\delta_j\ge2T-1$ eventually, because every sum of two holes is at most $2T-2$. In particular this recovers [1, Theorem 2]. For every $T\ge2$, the constant $2T-1$ is the smallest integer bound that works for all complete sequences with this threshold.

**Sharpness.** Fix $T\ge2$. Start with $2T$ copies of $T$, followed by one copy of each integer from $T+1$ to $2T-1$. The prefix total $S$ is less than $4T^2$, and the sums are exactly

$$
D_T(S)=\{0,S\}\cup[T,S-T].
$$

Indeed, for $T\le z\le S/2$, write $z=qT+r$ with $0\le r<T$. Here $1\le q<2T$. Use $q$ copies of $T$ if $r=0$, otherwise $q-1$ copies and the term $T+r$. Complementation covers the other half, and the least term is $T$.

Whenever the current sums are $D_T(S)$, put $x=S-T+1$ and append, in order,

$$
a=x-T+1=S-2T+2,\qquad b=x.
$$

The terms are nondecreasing. Initially $S\ge 2T^2$, so $a\ge2T-1$. After the block the total is $3x$ and the next first term $3x-2T+2$ exceeds $x$. The following identities hold, with $x\ge2T$.

$$
\begin{aligned}
D_T(S)\cup(a+D_T(S))&=D_T(2x)\setminus\{x\},\\
(D_T(2x)\setminus\{x\})\cup
(x+(D_T(2x)\setminus\{x\}))&=D_T(3x).
\end{aligned}
$$

For the first identity the two central intervals end at $x-1$ and start at $x+1$, respectively. The extra points $a$ and $S$ lie in those intervals. For the second, the two central intervals overlap or touch, and the missing values $x$ and $2x$ are supplied by translating zero and retaining the old total.

Iterating gives a complete sequence with least threshold $T$ and $H=[1,T-1]$. Its successive slacks on each block are $2T-2$ and $x$. The middle sum $x$ is missing after the first step of every block. This proves sharpness.

**Bounded slack with success.** For $T=2$, start with $2,3,4$ and repeatedly append $S-3$ at total $S$. The initial sums are $D_2(9)$ and the union with their translate by $S-3$ gives $D_2(2S-3)$ at every step. Slack stays equal to 3, with all central intervals filled. The two-step construction above also works from this seed. Either rule restores the same form, so one can separate successive failures by arbitrarily many good steps.

## 5. Relation to the original deletion question

[Problem 348](https://erdosproblemaday.com/problem/348) asks which integers $0\le m<n$ admit a complete nondecreasing integer sequence that stays complete after **every** deletion of $m$ indices and becomes incomplete after **every** deletion of $n$ indices. The answer is $m\le1$ by [1, Theorem 1]. The following account follows [1, §§2–3].

For $m=0$ use the powers of two starting at 1. Binary uniqueness makes infinitely many integers unavailable after any nonempty deletion.

For $m=1$ take $F_1=F_2=1$ and $F_{s+1}=F_s+F_{s-1}$ for $s\ge2$. After removing $F_j$, the retained sum before each $F_s$ with $s>j$ is $F_{s+1}-1-F_j\ge F_s-1$. The same bound holds before the deletion without subtracting $F_j$. A new term of size at most one plus the current total preserves full coverage from zero to the new total. Thus every single deletion works.

After deleting $F_i,F_j$ with $i<j$, all $x_t=F_{j+2t+1}-1$ for $t\ge0$ are missing. Before $F_{j+1}$ the retained total is $F_{j+1}-1-F_i<x_0$. For $t>0$ put $s=j+2t$. Terms beyond $s$ are too large, and the retained total strictly before $s$ is $F_{s+1}-1-F_i-F_j<x_t$. Using $F_s$ would represent $x_t-F_s=x_{t-1}$ with the other terms. This proves the assertion by induction. Any larger deletion contains a pair.

For $m\ge2$, restoring terms shows that every pair deletion and every single deletion preserve completeness. First suppose the sequence is positive and unbounded. For any fixed $i$, completeness after deleting $a_i$ forces $a_{j+1}\le S_j-a_i+1$ eventually. Otherwise $S_j-a_i+1$ would be missing for arbitrarily large $j$. Hence $\delta_j\to\infty$.

Let a finite deletion $D$ of total $C$ leave a complete sequence $B$. Its late prefix slacks are the corresponding original ones minus $C$, so §4 applies to $B$ at its own completeness threshold $T$. Choose a prefix of $B$ of total $S$ covering $[T,S-T]$ and containing a term $u>2T+C$. Take any occurrence $v$ beyond that prefix. Let $Q$ be the subset sums of the tail with $v$ removed. The sums after deleting just $u,v$ from the original sequence lie in $Q+[0,S-u+C]$. By completeness, sufficiently late consecutive elements of $Q$ differ by at most $S-u+C+1<S-2T+1$. Thus the intervals $[q+T,q+S-T]$ for $q\in Q$ cover all sufficiently large integers. These are sums of $B$ without $v$. Starting from the empty deletion, we can therefore enlarge a successful deletion to any prescribed finite size, contradicting failure for every deletion of size $n$.

A bounded nondecreasing integer sequence is eventually constant, so deleting finitely many late terms leaves its set of sums unchanged. An unbounded one has only finitely many nonpositive terms. Discard zeros, replace negatives by absolute values and reorder. For any deletion among the nonzero occurrences, the modified sums are the original ones translated by the sum of the absolute values of the surviving negative terms, since $\{0,c\}=c+\{0,-c\}$. This preserves eventual completeness and reduces the question to the positive case.

## 6. Sparse pairs and simultaneous finite deletions

This is the second theorem from [submission zj490p](https://erdosproblemaday.com/submission/zj490p). Geneson [1, Proposition 5] assumes that **every** pair of indices can be deleted. Here we only assume the existence of successful pairs arbitrarily far out. We use the central interval conclusion of [1, Theorem 2], which also follows from §4.

Keep the positive, nondecreasing, complete sequence $A$ of §1. A finite set $D$ of original indices is **successful** if the sequence with those occurrences removed still represents every sufficiently large integer. The threshold may depend on $D$. Restoring terms preserves every representation, so every subset of a successful set is successful.

**Sparse-pair theorem.** The following are equivalent.

1. For every $L$ there is a successful pair $\{i,j\}$ with $L<i<j$.
2. There are successful finite sets of arbitrarily large cardinality.
3. There is one strictly increasing sequence $j_1,j_2,\ldots$ such that for every successful finite $D$ there exists $s$ such that $D\cup F$ is successful for **every finite** $F\subseteq\{j_s,j_{s+1},\ldots\}$.

In (3) the sequence is chosen before $D$. Only the start of the tail may depend on $D$. The threshold for completeness may depend on both $D$ and $F$. We make no assertion about deleting the entire infinite tail.

**(3) implies (2).** Take $D=\varnothing$ and choose as many indices as desired from its tail.

**(2) implies (1).** A successful set of size at least $L+2$ contains two indices above $L$. Their pair is successful by downward closure.

**(1) implies (3).** We first prove a transfer statement. For each successful finite $D$, there is a cutoff such that whenever $\{i,j\}$ is successful and $i<j$ are both past that cutoff, $D\cup\{j\}$ is successful.

If $A$ is bounded, its terms are eventually constant. Past the constant tail's start and all indices in $D$, the occurrence at $j$ can be replaced in any finite representation by an unused later copy. This proves transfer in this case.

Now let $a_i\to\infty$. Condition (1) supplies successful singletons $i$ with arbitrarily large $a_i$. For any fixed such $i$ we have eventually

$$
a_{k+1}\le S_k-a_i+1.
$$

Indeed, if this fails for arbitrarily large $k\ge i$, the numbers $S_k-a_i+1$ tend to infinity along those cuts. Each exceeds the entire retained prefix sum and is below every later term. This contradicts success of $\{i\}$. It follows that $\delta_k=S_k-a_{k+1}\to\infty$.

Fix a successful $D$, let $C=\sum_{d\in D}a_d$, and let $R$ be a completeness threshold after deleting $D$. Beyond $D$ the retained prefix slack equals $\delta_k-C$. By §4 applied to the retained sequence, the surviving terms among the first $k$ original indices represent

$$
[R,S_k-C-R]
$$

for every sufficiently large $k$. Choose the cutoff for $i$ so that $i$ is beyond $D$, $a_i\ge C+2R$, and this interval conclusion holds at $k=j-1$ for every $j>i$.

Given a successful pair $\{i,j\}$ past that cutoff, let $U$ be its threshold. For any $x\ge U+R$, represent $x-R$ avoiding $i,j$. Write the sum as $p+q$, with $p$ from indices strictly before $j$ and $q$ from indices strictly after $j$. We have

$$
0\le p\le S_{j-1}-a_i,\qquad
R\le p+R\le S_{j-1}-C-R.
$$

Replace the entire prefix contribution by a representation of $p+R$ before $j$ avoiding $D$. The suffix for $q$ cannot use $D$ or $j$. Together they represent $x$ avoiding $D\cup\{j\}$. We are allowed to use $i$ again. This proves transfer.

**One sequence for all successful sets.** Start with $j_0=0$. After choosing $j_t$, take the maximum of the transfer cutoffs for all successful subsets of $\{1,\ldots,j_t\}$. This family is finite and contains the empty set. By (1) we can take a successful pair beyond both that maximum and $j_t$. Choose its later endpoint as $j_{t+1}$. Thus **every** successful subset of $\{1,\ldots,j_t\}$ remains successful on adjoining $j_{t+1}$.

For a given successful finite $D$, choose $s$ with $D\subseteq\{1,\ldots,j_{s-1}\}$. For any finite $F$ in the tail, adjoin its elements in increasing order. Just before adjoining $j_t\in F$, the set so far lies in $\{1,\ldots,j_{t-1}\}$ and is successful by induction. Hence every step succeeds. This proves (3).

In particular, if every deletion of $m\ge2$ terms succeeds, every pair succeeds by downward closure. Condition (2) then gives successful deletions of every finite size. This recovers the exclusion in §5 for positive sequences.

### 6.1. Formal statement and checks

[Lean source](../lean/Erdos348Sparse.lean) uses zero-based indices, so $L<i$ in (1) becomes `L ≤ i`. A deletion is a predicate on the original indices. `Bounded` means the indices all lie below some natural number, exactly finiteness here.

- `good_iff_sublists` identifies success with eventual coverage by sums of sublists of the retained prefix, listed newest first. Equal values at distinct positions remain separate occurrences.
- `transfer` proves the cutoff statement. For the unbounded case the code uses the full sum through a bound on $D$ as a convenient upper bound on $C$.
- `sparse_pairs` proves both equivalences, (1) with (2) and (1) with (3). The definition of `CommonTail` requires $F$ to be bounded. `LargeSets` witnesses cardinality at least $n$ by $n$ strictly increasing indices.

From the repository root run

~~~sh
cd lean
lake build Erdos348Sparse
lake env leanchecker --fresh Erdos348Sparse
~~~

The file imports the proof of §4 and uses no external mathematical library. The three printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Reference

[1] Jesse Geneson, [*Deletion thresholds and exponential examples for complete sequences*](https://arxiv.org/pdf/2609.25107), arXiv:2609.25107v1, 2026. See Theorems 1 and 2, Proposition 5, Lemmas 6–8 and the two transitions in §4.3.
