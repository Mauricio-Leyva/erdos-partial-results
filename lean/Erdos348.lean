/-!
A central interval criterion for complete sequences, related to Erdős #348.
See erdos-348-prefix-sums/PROOF.md. We adapt the cut argument of
Jesse Geneson, arXiv:2609.25107, Section 4, using pairs of missing sums.

Indices start at zero. A prefix of length j ends just before a j.
The equation S j = a j + e + f avoids truncated subtraction in the criterion.
-/
namespace Erdos348

def total (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total a n + a n

def rep (a : Nat → Nat) : Nat → Nat → Prop
  | 0, x => x = 0
  | n+1, x => rep a n x ∨ ∃ y, rep a n y ∧ x = y + a n

def occurs (a : Nat → Nat) (x : Nat) := ∃ n, rep a n x

def central (a : Nat → Nat) (T : Nat) :=
  ∃ K, ∀ n, K ≤ n → ∀ x, T ≤ x → x + T ≤ total a n → rep a n x

def avoids (a : Nat → Nat) :=
  ∃ K, ∀ j, K ≤ j → ∀ e f, ¬ occurs a e → ¬ occurs a f →
    total a j ≠ a j + e + f

structure Complete (a : Nat → Nat) (T : Nat) : Prop where
  pos : ∀ i, 0 < a i
  mono : ∀ {i j}, i ≤ j → a i ≤ a j
  covers : ∀ x, T ≤ x → occurs a x

variable {a : Nat → Nat} {T j n x y e f : Nat}

private theorem extend (h : rep a j x) (le : j ≤ n) : rep a n x := by
  induction le with
  | refl => exact h
  | step _ ih => rw [rep]; exact .inl ih

private theorem addAt (h : rep a j x) (le : j < n) : rep a n (x + a j) := by
  apply extend (j := j+1) _ le
  rw [rep]
  exact .inr ⟨x, h, rfl⟩

private theorem repBound (h : rep a n x) : x ≤ total a n := by
  induction n generalizing x with
  | zero => simp [rep, total] at *; omega
  | succ k ih =>
    rw [total]
    rw [rep] at h
    rcases h with h | ⟨w,hw,eq⟩
    · have := ih h; omega
    · have := ih hw; omega

private theorem reflectRep (h : rep a n x) (eq : x + y = total a n) :
    rep a n y := by
  induction n generalizing x y with
  | zero => simp [rep, total] at *; omega
  | succ n ih =>
    rw [total] at eq
    rw [rep] at h ⊢
    rcases h with h | ⟨z, hz, hx⟩
    · have le := repBound h
      exact .inr ⟨total a n - x, ih h (by omega), by omega⟩
    · exact .inl (ih hz (by omega))

private theorem total_le (a : Nat → Nat) (le : j ≤ n) : total a j ≤ total a n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; omega

private theorem grows (c : Complete a T) (n : Nat) : n ≤ total a n := by
  induction n with
  | zero => omega
  | succ n ih => rw [total]; have := c.pos n; omega

private theorem small (a : Nat → Nat) (B : Nat) :
    ∃ L, ∀ n, L ≤ n → ∀ x, x ≤ B → occurs a x → rep a n x := by
  induction B with
  | zero =>
    refine ⟨0, fun n _ x hx _ => extend (j := 0) ?_ (by omega)⟩
    rw [rep]; omega
  | succ b ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases h : occurs a (b+1)
    · obtain ⟨k, hk⟩ := h
      refine ⟨l+k, fun n hn x hx ho => ?_⟩
      by_cases eq : x = b+1
      · subst x; exact extend hk (by omega)
      · exact hl n (by omega) x (by omega) ho
    · refine ⟨l, fun n hn x hx ho => hl n hn x ?_ ho⟩
      have : x ≠ b+1 := fun eq => h (eq ▸ ho)
      omega

private theorem before (c : Complete a T) (h : occurs a x) (lt : x < a j) :
    rep a j x := by
  obtain ⟨n, hn⟩ := h
  induction n with
  | zero => exact extend hn (by omega)
  | succ n ih =>
    by_cases hj : n < j
    · exact extend hn hj
    have := c.mono (show j ≤ n by omega)
    rw [rep] at hn
    rcases hn with h | ⟨y, _, he⟩
    · exact ih h
    · omega

private theorem firstCut (c : Complete a T) (hi : x+T ≤ total a n)
    (miss : ¬ rep a n x) : ∃ j, j < n ∧ ∃ e, e < T ∧ total a j = x+e := by
  induction n with
  | zero =>
    rw [total] at hi
    exact False.elim (miss (by rw [rep]; omega))
  | succ n ih =>
    rw [total] at hi
    by_cases h : x + T ≤ total a n
    · obtain ⟨j, hj, u⟩ := ih h (fun r => miss (extend r (by omega)))
      exact ⟨j, by omega, u⟩
    by_cases le : x ≤ total a n
    · exact ⟨n, by omega, total a n - x, by omega, by omega⟩
    have r := before c (c.covers (total a n + a n - x) (by omega))
      (show total a n + a n - x < a n by omega)
    exact False.elim (miss (reflectRep (extend r (by omega)) (by rw [total]; omega)))

-- Centrality forces avoidance, with no assumption of growth beyond positivity.
theorem necessary (c : Complete a T) (hc : central a T) : avoids a := by
  obtain ⟨K, hK⟩ := hc
  refine ⟨K+4*T, fun i hi u v hu hv he => ?_⟩
  have lt (z : Nat) (h : ¬ occurs a z) : z < T := by
    by_cases h' : T ≤ z
    · exact False.elim (h (c.covers _ h'))
    · omega
  have := grows c i
  have su := lt u hu
  have sv := lt v hv
  have r := hK (i+1) (by omega) (a i+v) (by omega) (by rw [total]; omega)
  rw [rep] at r
  rcases r with r | ⟨z, hz, eq⟩
  · exact hu ⟨i, reflectRep r (by omega)⟩
  · have eq' : v = z := by omega
    rw [eq'] at hv
    exact hv ⟨i, hz⟩

private theorem bounded (c : Complete a T) (B : Nat) (bound : ∀ i, a i ≤ B) :
    central a T := by
  obtain ⟨l, hl⟩ := small a (T+B)
  have fill (k : Nat) (hk : l ≤ k) :
      ∀ z, T ≤ z → z + total a l ≤ total a k + T+B → rep a k z := by
    induction hk with
    | refl =>
      intro z hz h
      exact hl l (by omega) z (by omega) (c.covers _ hz)
    | @step k hk ih =>
      intro z hz h
      rw [total] at h
      by_cases short : z ≤ T+B
      · exact hl _ (Nat.le.step hk) _ short (c.covers _ hz)
      · have := bound k
        rw [rep]
        exact .inr ⟨z-a k, ih _ (by omega) (by omega), by omega⟩
  refine ⟨l + 2*total a l, fun k hk z hz h => ?_⟩
  have := grows c k
  by_cases left : z + total a l ≤ total a k + T+B
  · exact fill k (by omega) _ hz left
  · exact reflectRep (fill k (by omega) (total a k - z) (by omega) (by omega)) (by omega)

private structure Pair (a : Nat → Nat) (T j n e f : Nat) : Prop where
  later : j < n
  order : e ≤ f
  top : f < T
  first : ¬ occurs a e
  last : ¬ occurs a f
  miss : ¬ rep a n (total a j - e)
  miss' : ¬ rep a n (total a j - f)

private def Large (a : Nat → Nat) (T L : Nat) :=
  (∀ z, z ≤ T → occurs a z → rep a L z) ∧ 3*T < a L

private def Diverges (a : Nat → Nat) := ∀ b, ∃ i, b < a i

private theorem largeCut (c : Complete a T) (u : Diverges a) (m : Nat) :
    ∃ L, m ≤ L ∧ Large a T L := by
  obtain ⟨q,hq⟩ := small a T
  obtain ⟨i,hi⟩ := u (3*T)
  have := c.mono (show i ≤ m+q+i by omega)
  exact ⟨m+q+i, by omega, hq _ (by omega), by omega⟩

private theorem locate {L : Nat} (c : Complete a T) (big : Large a T L)
    (hx : total a L < x) (h : x+T ≤ total a n) (miss : ¬ rep a n x) :
    ∃ i u, L < i ∧ i < n ∧ u < T ∧ total a i = x+u ∧ ¬ occurs a u := by
  obtain ⟨i, hi, u, hu, he⟩ := firstCut c h miss
  have li : L < i := by
    by_cases h' : i ≤ L
    · have := total_le a h'; omega
    · omega
  refine ⟨i,u,li,hi,hu,he,fun ho => miss ?_⟩
  have r : rep a i u := extend (big.1 u (by omega) ho) (by omega)
  exact extend (reflectRep r (by omega)) (by omega)

private theorem separated {L i k : Nat} (c : Complete a T) (big : Large a T L)
    (li : L < i) (ik : i < k) : total a i + 3*T < total a k := by
  have := c.mono (show L ≤ i by omega)
  have := big.2
  have h := total_le a (show i+1 ≤ k by omega)
  rw [total] at h
  omega

-- A short pair of missing sums has a common cut.
private theorem localPair {L : Nat} (c : Complete a T) (big : Large a T L)
    (hx : total a L < x) (hxy : x ≤ y) (near : y ≤ x+2*T)
    (h : y+T ≤ total a n) (mx : ¬ rep a n x) (my : ¬ rep a n y) :
    ∃ i u v, L < i ∧ Pair a T i n u v ∧ total a i = x+v ∧ total a i = y+u := by
  obtain ⟨i,v,li,hi,hv,iv,ov⟩ := locate c big hx (by omega) mx
  obtain ⟨k,u,lk,_,hu,ku,ou⟩ := locate c big (by omega) h my
  have eq : i = k := by
    by_cases lt : i < k
    · have := separated c big li lt; omega
    by_cases gt : k < i
    · have := separated c big lk gt; omega
    omega
  subst k
  exact ⟨i,u,v,li,⟨hi,by omega,hv,ou,ov,by rwa [show total a i-u = y by omega],
      by rwa [show total a i-v = x by omega]⟩,iv,ku⟩

-- If a suffix consists of copies of a j, none can be used to make a j + e.
private theorem trim (hj : j ≤ n)
    (h : ∀ i, j ≤ i → i < n → a i = a j) (hole : ¬ occurs a e)
    (r : rep a n (a j+e)) : rep a j (a j+e) := by
  induction hj with
  | refl => exact r
  | @step k hk ih =>
    rw [rep] at r
    rcases r with r | ⟨z,rz,hz⟩
    · exact ih (fun i h1 h2 => h i h1 (by omega)) r
    · have := h k hk (by omega)
      have eq : z = e := by omega
      subst z
      exact False.elim (hole ⟨k,rz⟩)

private theorem firstLarger (c : Complete a T) (hj : j ≤ n) (lt : a j < a n) :
    ∃ i, j < i ∧ i ≤ n ∧ a j < a i ∧ ∀ k, j ≤ k → k < i → a k ≤ a j := by
  induction hj with
  | refl => omega
  | @step n hn ih =>
    by_cases h : ∃ k, j ≤ k ∧ k ≤ n ∧ a j < a k
    · obtain ⟨k,hk,kn,gt⟩ := h
      have := c.mono kn
      obtain ⟨i,h1,h2,h3,h4⟩ := ih (by omega)
      exact ⟨i,h1,by omega,h3,h4⟩
    · exact ⟨n+1, Nat.lt_succ_of_le hn, by omega, lt, fun k hk ki => by
        by_cases h' : a j < a k
        · exact False.elim (h ⟨k,hk,by omega,h'⟩)
        · omega⟩

private theorem jump {r : Nat} (c : Complete a T) (p : Pair a T j n e f)
    (large : T ≤ a j) (jr : j ≤ r) (gt : a j < a r) :
    ∃ i, j < i ∧ i ≤ r ∧ a j < a i ∧ a i ≤ a j + e := by
  obtain ⟨i,ji,ir,lt,h⟩ := firstLarger c jr gt
  refine ⟨i,ji,ir,lt,?_⟩
  by_cases smallGap : a i ≤ a j + e
  · exact smallGap
  have repi := before c (c.covers (a j+e) (by omega)) (show a j+e < a i by omega)
  have eqs : ∀ k, j ≤ k → k < i → a k = a j := by
    intro k hk ki
    have := c.mono hk
    have := h k hk ki
    omega
  have rj := trim (Nat.le_of_lt ji) eqs p.first repi
  have le := repBound rj
  have r' := reflectRep rj (y := total a j-(a j+e)) (by omega)
  have s := addAt r' p.later
  rw [show total a j-(a j+e)+a j = total a j-e by omega] at s
  exact False.elim (p.miss s)

-- Bring a cut back to the start of a run, preserving both missing labels.
private theorem normalize {L : Nat} (c : Complete a T) (p : Pair a T j n e f)
    (low : T ≤ L) (big : a L < a j) :
    ∃ i m, L < i ∧ Pair a T i m e f ∧ a (i-1) < a i := by
  induction j generalizing n with
  | zero => have := c.mono (show 0 ≤ L by omega); omega
  | succ j ih =>
    by_cases lt : a j < a (j+1)
    · have h : L < j+1 := by
        by_cases g : j+1 ≤ L
        · have := c.mono g; omega
        · omega
      exact ⟨j+1,n,h,p,lt⟩
    have eq : a (j+1) = a j := by have := c.mono (show j ≤ j+1 by omega); omega
    have late := p.later
    have lj : L < j := by
      by_cases jl : j ≤ L
      · have := c.mono jl; omega
      · omega
    have reduce (z : Nat) (lz : z < T) (miss : ¬ rep a n (total a (j+1)-z)) :
        ¬ rep a (j+1) (total a j-z) := by
      intro r
      have hz : z ≤ total a j := by
        by_cases h : z ≤ total a j
        · exact h
        · have g := grows c j
          omega
      have s := addAt r late
      rw [eq, show total a j-z+a j = total a (j+1)-z by rw [total]; omega] at s
      exact miss s
    exact ih (n := j+1) ⟨by omega,p.order,p.top,p.first,p.last,
        reduce _ (Nat.lt_of_le_of_lt p.order p.top) p.miss,reduce _ p.top p.miss'⟩ (by omega)

-- Avoidance is used here. If the difference had bounded size, it would
-- already have to be a global hole and would pair with z.
private theorem retreat (c : Complete a T) (av : avoids a) (B : Nat) :
    ∃ K, ∀ i m z, K ≤ i → i < m → z < T → ¬ occurs a z →
      ¬ rep a m (total a i-z) →
      ∃ w, B < w ∧ total a i = w + a i + z ∧
        ∀ r, i ≤ r → r < m → a r ≤ w+a i → ¬ rep a i (w+a i-a r) := by
  obtain ⟨l, hl⟩ := av
  obtain ⟨k, hk⟩ := small a B
  refine ⟨l+k+2*T, fun i m z hi im zt hz miss => ?_⟩
  have g := grows c i
  have le : a i ≤ total a i - z := by
    by_cases b : total a i - z < a i
    · have h := before c (c.covers _ (by omega)) b
      exact False.elim (miss (extend h (by omega)))
    · omega
  let w := total a i - z - a i
  have eq : total a i = w + a i + z := by unfold w; omega
  have no (r : Nat) (ir : i ≤ r) (rm : r < m) (lr : a r ≤ w+a i) :
      ¬ rep a i (w+a i-a r) := by
    intro h
    have v := addAt (extend h ir) rm
    rw [show w+a i-a r+a r = total a i-z by omega] at v
    exact miss v
  refine ⟨w, ?_, eq, no⟩
  by_cases b : w ≤ B
  · have nw : ¬ occurs a w := by
      intro hw
      have bad := no i (by omega) im (by omega)
      rw [Nat.add_sub_cancel] at bad
      exact bad (hk i (by omega) _ b hw)
    exact False.elim (hl i (by omega) z w hz nw (by omega))
  · omega

private def Recurs (a : Nat → Nat) (T d b : Nat) :=
  ∀ K, ∃ i m u v, K ≤ i ∧ Pair a T i m u v ∧ d ≤ v-u ∧ b ≤ u

-- A bounded predicate with a witness has a maximum.
private theorem greatest (P : Nat → Prop) (bound : Nat) (zero : P 0) :
    ∃ d, P d ∧ ∀ k, k ≤ bound → P k → k ≤ d := by
  induction bound with
  | zero => exact ⟨0, zero, fun _ le _ => le⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1, h, fun _ le _ => le⟩
    obtain ⟨d, hd, maxd⟩ := ih
    refine ⟨d,hd,fun k le hk => maxd k ?_ hk⟩
    have : k ≠ n+1 := fun eq => h (eq ▸ hk)
    omega

private theorem cutoff {d b : Nat} (h : ¬ Recurs a T d b) :
    ∃ K, ∀ i m u v, K ≤ i → Pair a T i m u v → d ≤ v-u → b ≤ u → False := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro K
  apply Classical.byContradiction
  intro hh
  exact bad ⟨K,fun i m u v le p hd hb => hh ⟨i,m,u,v,le,p,hd,hb⟩⟩

private theorem extremal (r : Recurs a T 0 0) :
    ∃ d b K, Recurs a T d b ∧
      ∀ i m u v, K ≤ i → Pair a T i m u v → d ≤ v-u → v-u = d ∧ u ≤ b := by
  obtain ⟨d, hd, md⟩ := greatest (fun z => Recurs a T z 0) T r
  obtain ⟨b, hb, mb⟩ := greatest (fun z => Recurs a T d z) T hd
  have out (u v : Nat) (h : Recurs a T u v) : u ≤ T ∧ v ≤ T := by
    obtain ⟨i,m,x,y,_,p,hu,hv⟩ := h 0
    have := p.order
    have := p.top
    omega
  have nd : ¬ Recurs a T (d+1) 0 := by
    intro h
    have := md _ (out _ _ h).1 h
    omega
  have nb : ¬ Recurs a T d (b+1) := by
    intro h
    have := mb _ (out _ _ h).2 h
    omega
  obtain ⟨l,hl⟩ := cutoff nd
  obtain ⟨k,hk⟩ := cutoff nb
  refine ⟨d,b,l+k,hb,fun i m u v le p h => ?_⟩
  have nd' : ¬ (d+1 ≤ v-u) := fun t => hl i m u v (by omega) p t (Nat.zero_le _)
  have nb' : ¬ (b+1 ≤ u) := hk i m u v (by omega) p h
  omega

private theorem recurringPair (c : Complete a T) (u : Diverges a) (h : ¬ central a T) :
    Recurs a T 0 0 := by
  intro K
  obtain ⟨L,kl,big⟩ := largeCut c u K
  obtain ⟨m,hm⟩ := u (total a L)
  apply Classical.byContradiction
  intro bad
  refine h ⟨m,fun n mn z low high => ?_⟩
  apply Classical.byContradiction
  intro miss
  have lt : total a L < z := by
    have := c.mono mn
    by_cases l : z < a n
    · exact False.elim (miss (before c (c.covers _ low) l))
    · omega
  obtain ⟨i,e,f,li,p,_⟩ := localPair c big lt (Nat.le_refl _) (by omega) high miss miss
  exact bad ⟨i,n,e,f,by omega,p,by omega,by omega⟩

-- Subtract a r from the smaller sum and a j from the larger one.
-- Their separation increases by a r - a j, possibly zero.
private theorem transfer {L : Nat} (c : Complete a T) (av : avoids a)
    (big : Large a T L) :
    ∃ K, ∀ i m u v r, K ≤ i → Pair a T i m u v → i ≤ r → r < m →
      a r ≤ a i + T → ∃ l b d, L < l ∧ Pair a T l i b d ∧
        d-b = v-u + (a r-a i) ∧ total a l + a i + u = total a i + b := by
  obtain ⟨k,hk⟩ := retreat c av (total a L + T)
  refine ⟨k+L,fun i m u v r hi p ir rm smallGap => ?_⟩
  have uv := p.order
  have vt := p.top
  have gap := c.mono ir
  have ai : 3*T < a i := Nat.lt_of_lt_of_le big.2 (c.mono (by omega))
  obtain ⟨x,hx,ex,mx⟩ := hk i m v (by omega) p.later vt p.last p.miss'
  obtain ⟨y,hy,ey,my⟩ := hk i m u (by omega) p.later (by omega) p.first p.miss
  have ry := my i (Nat.le_refl _) p.later (by omega)
  rw [Nat.add_sub_cancel] at ry
  have rx := mx r ir rm (by omega)
  obtain ⟨l,b,d,ll,q,el,er⟩ := localPair c big (x := x+a i-a r) (y := y)
    (by omega) (by omega) (by omega) (by omega) rx ry
  have := q.order
  exact ⟨l,b,d,ll,q,by omega,by omega⟩

private theorem stepBound (a : Nat → Nat) {i l : Nat} (h : l+1 < i) :
    total a l + a l + a (i-1) ≤ total a i := by
  cases i with
  | zero => omega
  | succ i =>
    have h' := total_le a (show l+1 ≤ i by omega)
    rw [total] at h' ⊢
    simp only [Nat.add_sub_cancel]
    omega

private theorem unbounded (c : Complete a T) (u : Diverges a) (av : avoids a) :
    central a T := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,b,K,recurs,best⟩ := extremal (recurringPair c u bad)
  obtain ⟨L,kl,bl⟩ := largeCut c u K
  obtain ⟨A,step1⟩ := transfer c av bl
  obtain ⟨M,lm,bm⟩ := largeCut c u (A+L)
  obtain ⟨B,step2⟩ := transfer c av bm
  obtain ⟨N,hn⟩ := u (a (B+M+T))
  obtain ⟨j,n,e,f,jn,p,wide,high⟩ := recurs N
  have hj := Nat.lt_of_lt_of_le hn (c.mono jn)
  obtain ⟨i,m,hi,q,rise⟩ := normalize c p (L := B+M+T) (by omega) hj
  obtain ⟨l,s,t,ml,w,width,shift⟩ :=
    step2 i m e f i (by omega) q (by omega) q.later (by omega)
  have st := w.order
  have tf := w.top
  have ef := q.order
  have ft := q.top
  have li := w.later
  have al : 3*T < a l := Nat.lt_of_lt_of_le bm.2 (c.mono (by omega))
  have opt := best l i s t (by omega) w (by omega)
  have grow : a l < a i := Nat.lt_of_le_of_lt (c.mono (by omega)) rise
  obtain ⟨r,lr,ri,ar,jumpSize⟩ := jump c w (by omega) (Nat.le_of_lt li) grow
  by_cases earlier : r < i
  · obtain ⟨k,x,y,lk,v,larger,_⟩ :=
      step1 l i s t r (by omega) w (by omega) earlier (by omega)
    have := best k l x y (by omega) v (by omega)
    omega
  have eq : r = i := by omega
  subst r
  by_cases far : l+1 < i
  · have h := stepBound a far
    have h' := c.mono (show l ≤ i-1 by omega)
    omega
  have next : i = l+1 := by omega
  rw [next, total] at shift
  rw [next] at grow
  omega

/-- For a complete nondecreasing positive sequence the central intervals
are eventually filled iff eventually no prefix total equals the next term
plus two globally missing nonnegative integers, allowing repetition. -/
theorem central_iff_avoids (c : Complete a T) : central a T ↔ avoids a := by
  refine ⟨necessary c, fun av => ?_⟩
  by_cases h : Diverges a
  · exact unbounded c h av
  · have b : ∃ B, ∀ i, a i ≤ B := by
      apply Classical.byContradiction
      intro nb
      apply h
      intro B
      apply Classical.byContradiction
      intro nh
      apply nb
      refine ⟨B,fun i => ?_⟩
      by_cases hi : B < a i
      · exact False.elim (nh ⟨i,hi⟩)
      · omega
    obtain ⟨B,hB⟩ := b
    exact bounded c B hB

/-- A fixed margin 2*T-1 already suffices. In particular this implies
Geneson's Theorem 2 when the prefix slack tends to positive infinity. -/
theorem fixed_margin (c : Complete a T)
    (margin : ∃ K, ∀ j, K ≤ j → a j + 2*T ≤ total a j + 1) : central a T := by
  obtain ⟨K, h⟩ := margin
  apply (central_iff_avoids c).mpr
  refine ⟨K, fun j hj e f he hf eq => ?_⟩
  have lt (z : Nat) (hz : ¬ occurs a z) : z < T := by
    by_cases ht : T ≤ z
    · exact False.elim (hz (c.covers z ht))
    · omega
  have := lt e he
  have := lt f hf
  have := h j hj
  omega

end Erdos348

#print axioms Erdos348.central_iff_avoids
#print axioms Erdos348.fixed_margin
