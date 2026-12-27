import Erdos348

/-! Finite deletions for Erdős #348. Indices start at zero.
A deletion is a predicate on the original indices, finite iff bounded.
Its masked sequence has zeros precisely at deleted indices. -/
namespace Erdos348
namespace Sparse

abbrev Del := Nat → Prop
def Bounded (D : Del) := ∃ L, ∀ i, D i → i < L
noncomputable def mask (a : Nat → Nat) (D : Del) (i : Nat) :=
  open Classical in if D i then 0 else a i
def Good (a : Nat → Nat) (D : Del) :=
  ∃ T, ∀ x, T ≤ x → occurs (mask a D) x

def LatePairs (a : Nat → Nat) :=
  ∀ L, ∃ i j, L ≤ i ∧ i < j ∧ Good a (fun k => k = i ∨ k = j)

-- A bounded set with at least n indices, witnessed in increasing order.
def LargeSets (a : Nat → Nat) :=
  ∀ n : Nat, ∃ D : Del, Bounded D ∧ Good a D ∧
    ∃ f : Nat → Nat, (∀ i, i < n → D (f i)) ∧
      ∀ i j, i < j → j < n → f i < f j

def CommonTail (a : Nat → Nat) :=
  ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
    ∀ D : Del, Bounded D → Good a D → ∃ s, ∀ F : Del, Bounded F →
      (∀ i, F i → ∃ t, s ≤ t ∧ f t = i) → Good a (fun i => D i ∨ F i)

variable {a : Nat → Nat} {T n x i j : Nat} {D E : Del}

/-- The surviving values among indices 0,...,n-1, newest first. -/
noncomputable def retained (a : Nat → Nat) (D : Del) : Nat → List Nat
  | 0 => []
  | n+1 => open Classical in
      if D n then retained a D n else a n :: retained a D n

theorem rep_iff_sublist (a : Nat → Nat) (D : Del) (n x : Nat) :
    rep (mask a D) n x ↔
      ∃ l : List Nat, l.Sublist (retained a D n) ∧ l.sum = x := by
  classical
  induction n generalizing x with
  | zero => simp [rep,retained,eq_comm]
  | succ n ih =>
    rw [rep,retained]
    by_cases h : D n
    · rw [ite_eq_left h,← ih]
      simp [mask,h]
    rw [ite_eq_right h]
    have val : mask a D n = a n := by simp [mask,h]
    rw [val]
    constructor
    · rintro (hx | ⟨y,hy,rfl⟩)
      · obtain ⟨l,hl,s⟩ := (ih x).mp hx
        exact ⟨l,hl.cons _,s⟩
      · obtain ⟨l,hl,s⟩ := (ih y).mp hy
        exact ⟨a n :: l,hl.cons_cons _,by rw [List.sum_cons,s,Nat.add_comm]⟩
    · rintro ⟨l,hl,s⟩
      rcases List.sublist_cons_iff.mp hl with sub | ⟨r,rfl,sub⟩
      · exact .inl ((ih x).mpr ⟨l,sub,s⟩)
      · rw [List.sum_cons] at s
        exact .inr ⟨r.sum,(ih _).mpr ⟨r,sub,rfl⟩,by omega⟩

/-- Good is exactly eventual representation by sublists after deletion. -/
theorem good_iff_sublists (a : Nat → Nat) (D : Del) :
    Good a D ↔ ∃ R, ∀ x, R ≤ x →
      ∃ n, ∃ l : List Nat, l.Sublist (retained a D n) ∧ l.sum = x := by
  simp only [Good,occurs,rep_iff_sublist]

private theorem extendRep (h : rep a n x) (le : n ≤ j) : rep a j x := by
  induction le with
  | refl => exact h
  | step _ ih => rw [rep]; exact .inl ih

private theorem down (h : Good a D) (sub : ∀ k, E k → D k) : Good a E := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := ht y hy
  refine ⟨k, ?_⟩
  clear hy
  induction k generalizing y with
  | zero => exact hk
  | succ k ih =>
    rw [rep] at hk ⊢
    rcases hk with hk | ⟨z,hz,rfl⟩
    · exact .inl (ih _ hk)
    by_cases hd : D k
    · simp [mask,hd]; exact .inl (ih _ hz)
    · have he : ¬ E k := fun e => hd (sub k e)
      exact .inr ⟨z,ih _ hz,by simp [mask,hd,he]⟩

-- Put the retained occurrences in their original order, without the zeros.
private noncomputable def count (D : Del) : Nat → Nat
  | 0 => 0
  | k+1 => open Classical in if D k then count D k else count D k + 1

private theorem count_le (D : Del) (h : i ≤ j) : count D i ≤ count D j := by
  induction h with
  | refl => omega
  | step k ih => rw [count]; split <;> omega

private theorem compress (c : Complete a T) (bd : Bounded D)
    {R : Nat} (cov : ∀ x, R ≤ x → occurs (mask a D) x) :
    ∃ b, Complete b R ∧ (∀ i, ¬ D i → b (count D i) = a i) ∧
      (∀ k, total b (count D k) = total (mask a D) k) ∧
      ∀ k x, rep b (count D k) x ↔ rep (mask a D) k x := by
  classical
  obtain ⟨L,hL⟩ := bd
  have big (k : Nat) : k ≤ count D (L+k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hn : ¬ D (L+k) := fun h => by have := hL _ h; omega
      change k+1 ≤ count D ((L+k)+1)
      rw [count, ite_eq_right hn]; omega
  have existsIndex (r : Nat) : ∃ i, ¬ D i ∧ count D i = r := by
    suffices ∀ k, r < count D k → ∃ i, ¬ D i ∧ count D i = r from
      this (L+(r+1)) (big (r+1))
    intro k
    induction k with
    | zero => simp [count]
    | succ k ih =>
      rw [count]
      split
      · exact ih
      · rename_i hn
        intro lt
        by_cases h : r < count D k
        · exact ih h
        · exact ⟨k,hn,by omega⟩
  let idx := fun r => Classical.choose (existsIndex r)
  have spec (r) : ¬ D (idx r) ∧ count D (idx r) = r :=
    Classical.choose_spec (existsIndex r)
  let b := fun r => a (idx r)
  have val (i) (hi : ¬ D i) : b (count D i) = a i := by
    let j := idx (count D i)
    obtain ⟨hj,eq⟩ : ¬ D j ∧ count D j = count D i := spec _
    have ji : j = i := by
      by_cases h : i+1 ≤ j
      · have := count_le D h; rw [count,ite_eq_right hi] at this; omega
      by_cases h' : j+1 ≤ i
      · have := count_le D h'; rw [count,ite_eq_right hj] at this; omega
      omega
    exact congrArg a ji
  have sums (k x) : rep b (count D k) x ↔ rep (mask a D) k x := by
    induction k generalizing x with
    | zero => simp [count,rep]
    | succ k ih =>
      by_cases h : D k
      · rw [count,ite_eq_left h,rep]
        simp [mask,h,ih]
      · rw [count,ite_eq_right h,rep,rep,val k h]
        simp only [ih,mask,ite_eq_right h]
  refine ⟨b, ⟨fun i => c.pos _, ?_, ?_⟩, val, ?_, sums⟩
  · intro i j le
    apply c.mono
    by_cases h : idx j + 1 ≤ idx i
    · have := count_le D h
      rw [count,ite_eq_right (spec j).1,(spec j).2,(spec i).2] at this
      omega
    omega
  · intro x hx
    obtain ⟨k,hk⟩ := cov x hx
    exact ⟨_,(sums k x).mpr hk⟩
  · intro k
    induction k with
    | zero => simp [count,total]
    | succ k ih =>
      by_cases h : D k
      · rw [count,ite_eq_left h,ih,total]; simp [mask,h]
      · rw [count,ite_eq_right h,total,ih,val k h,total]; simp [mask,h]

private theorem upper (h : rep a n x) : x ≤ total a n := by
  induction n generalizing x with
  | zero => simp [rep,total] at *; omega
  | succ k ih =>
    rw [total]
    rw [rep] at h
    rcases h with h | ⟨z,hz,rfl⟩
    · have := ih h; omega
    · have := ih hz; omega

private theorem loss (a : Nat → Nat) (i n : Nat) (hi : i < n) :
    total (mask a (fun k => k = i)) n + a i = total a n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [total,total]
    by_cases e : k = i
    · subst k
      have eq (r) (hr : r ≤ i) : total (mask a (fun k => k = i)) r = total a r := by
        induction r with
        | zero => rfl
        | succ t ht =>
          rw [total,total,ht (by omega)]
          simp [mask,show t ≠ i by omega]
      rw [eq i (by omega)]; simp [mask]
    · have := ih (by omega)
      simp [mask,e]
      omega

private theorem cost (a : Nat → Nat) {L : Nat} (hL : ∀ i, D i → i < L)
    (hn : L ≤ n) : total a n ≤ total (mask a D) n + total a L := by
  induction hn with
  | refl => omega
  | @step k hk ih =>
    have hd : ¬ D k := fun d => Nat.not_lt_of_ge hk (hL k d)
    rw [total,total]; simp [mask,hd]; omega

private theorem slack (c : Complete a T) (pairs : LatePairs a)
    (ub : ∀ b, ∃ i, b < a i) (B : Nat) :
    ∃ K, ∀ k, K ≤ k → a k + B ≤ total a k + 1 := by
  obtain ⟨u,hu⟩ := ub B
  obtain ⟨i,j,hui,_,pair⟩ := pairs u
  have bi := c.mono hui
  let E : Del := fun k => k = i
  obtain ⟨t, ht⟩ : Good a E := down pair (fun k h => Or.inl h)
  refine ⟨i+t+1, fun k hk => ?_⟩
  have ik : i < k := by omega
  have sum : total (mask a E) k + a i = total a k := loss a i k ik
  have large : t ≤ total (mask a E) k := by
    have grow (r) : r ≤ total (mask a E) (i+1+r) := by
      induction r with
      | zero => omega
      | succ r ih =>
        change r+1 ≤ total (mask a E) ((i+1+r)+1)
        have eq : mask a E (i+1+r) = a (i+1+r) := by simp [mask,E]; omega
        rw [total,eq]; have := c.pos (i+1+r); omega
    have := grow (k-(i+1))
    rw [show i+1+(k-(i+1)) = k by omega] at this
    omega
  by_cases h : a k ≤ total (mask a E) k + 1
  · omega
  obtain ⟨r,hr⟩ := ht (total (mask a E) k + 1) (by omega)
  have bound : rep (mask a E) k (total (mask a E) k + 1) := by
    induction r with
    | zero => exact extendRep hr (by omega)
    | succ r ih =>
      by_cases le : r < k
      · exact extendRep hr (by omega)
      rw [rep] at hr
      rcases hr with hr | ⟨z,_,hz⟩
      · exact ih hr
      · have := c.mono (show k ≤ r by omega)
        have eq : mask a E r = a r := by simp [mask,E,show r ≠ i by omega]
        rw [eq] at hz; omega
  have := upper bound
  omega

-- Apply the central interval theorem to a compressed sequence.
private theorem intervals (c : Complete a T) (pairs : LatePairs a)
    (ub : ∀ b, ∃ i, b < a i) {L R : Nat} (hL : ∀ i, D i → i < L)
    (cov : ∀ x, R ≤ x → occurs (mask a D) x) :
    ∃ K, ∀ k, K ≤ k → ∀ x, R ≤ x → x + R + total a L ≤ total a k →
      rep (mask a D) k x := by
  obtain ⟨b,cb,val,tot,sums⟩ := compress c ⟨L,hL⟩ cov
  obtain ⟨K,hK⟩ := slack c pairs ub (total a L + 2*R)
  have shift (r : Nat) : count D (L+r) = count D L + r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have hn : ¬ D (L+r) := fun h => by have := hL _ h; omega
      change count D ((L+r)+1) = (count D L + r)+1
      rw [count,ite_eq_right hn,ih]
  have center : central b R := by
    apply fixed_margin cb
    refine ⟨count D L + K, fun j hj => ?_⟩
    let k := L+(j-count D L)
    have eq : count D k = j := by unfold k; rw [shift]; omega
    have kl : L ≤ k := by unfold k; omega
    have no : ¬ D k := fun h => by have := hL k h; omega
    have := cost a hL kl
    have := hK k (by unfold k; omega)
    rw [← eq,val k no,tot]; omega
  obtain ⟨N,hN⟩ := center
  refine ⟨L+N, fun k hk x hx small => (sums k x).mp (hN _ ?_ _ hx ?_)⟩
  · have := shift (k-L)
    rw [show L+(k-L) = k by omega] at this; omega
  · rw [tot]; have := cost a hL (n:=k) (by omega); omega

private theorem samePrefix {b : Nat → Nat} (eq : ∀ k, k < n → a k = b k)
    (h : rep a n x) : rep b n x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [rep] at h ⊢
    have step := fun y => @ih y (fun k hk => eq k (by omega))
    rw [eq n (by omega)] at h
    rcases h with h | ⟨y,hy,rfl⟩
    · exact .inl (step _ h)
    · exact .inr ⟨y,step _ hy,rfl⟩

private theorem splice {b : Nat → Nat} {R : Nat}
    (base : ∀ y, rep a j y → rep b j (y+R))
    (eq : ∀ k, j ≤ k → a k = b k) (h : occurs a x) : occurs b (x+R) := by
  obtain ⟨n,hn⟩ := h
  have aux (k : Nat) (le : j ≤ k) : ∀ y, rep a k y → rep b k (y+R) := by
    induction le with
    | refl => exact base
    | @step k hk ih =>
      intro y hy
      rw [rep] at hy ⊢
      rcases hy with hy | ⟨z,hz,rfl⟩
      · exact .inl (ih _ hy)
      · rw [eq k hk]; exact .inr ⟨_,ih _ hz,by omega⟩
  exact ⟨j+n,aux _ (by omega) _ (extendRep hn (by omega))⟩

private theorem constantTail (c : Complete a T) (no : ¬ ∀ b, ∃ i, b < a i) :
    ∃ u, ∀ i, u ≤ i → a i = a u := by
  apply Classical.byContradiction
  intro neg
  apply no
  intro b
  induction b with
  | zero => exact ⟨0,c.pos 0⟩
  | succ b ih =>
    obtain ⟨u,hu⟩ := ih
    apply Classical.byContradiction
    intro nb
    apply neg
    refine ⟨u,fun i hi => ?_⟩
    have h := c.mono hi
    have h' : ¬ b+1 < a i := fun e => nb ⟨i,e⟩
    omega

private theorem skipConstant {L u : Nat} (hL : ∀ k, D k → k < L)
    (tail : ∀ k, u ≤ k → a k = a u) (lj : L ≤ j) (uj : u ≤ j)
    (good : Good a D) : Good a (fun k => D k ∨ k = j) := by
  let E : Del := fun k => D k ∨ k = j
  obtain ⟨R,hR⟩ := good
  refine ⟨R,fun y hy => ?_⟩
  obtain ⟨n,hn⟩ := hR y hy
  refine ⟨n+1,?_⟩
  change rep (mask a E) _ _
  clear hy
  induction n generalizing y with
  | zero => exact extendRep (show rep (mask a E) 0 y from hn) (by omega)
  | succ k ih =>
    by_cases lt : k < j
    · apply extendRep (n:=k+1) _ (by omega)
      apply samePrefix _ hn
      intro r hr
      by_cases h : D r <;> simp [mask,E,h,show r ≠ j by omega]
    rw [rep] at hn ⊢
    rcases hn with hn | ⟨z,hz,rfl⟩
    · exact .inl (ih _ hn)
    · have no (r) (hr : j ≤ r) : ¬ D r := fun d => by have := hL r d; omega
      refine .inr ⟨_,ih _ hz,?_⟩
      simp [mask,E,no k (by omega),no (k+1) (by omega), show k+1 ≠ j by omega,
        tail k (by omega),tail (k+1) (by omega)]

/-- Each sufficiently late good pair supplies an extension by its later index. -/
theorem transfer (c : Complete a T) (pairs : LatePairs a) (bd : Bounded D)
    (good : Good a D) :
    ∃ N, ∀ i j, N ≤ i → i < j → Good a (fun k => k = i ∨ k = j) →
      Good a (fun k => D k ∨ k = j) := by
  obtain ⟨L,hL⟩ := bd
  by_cases ub : ∀ b, ∃ i, b < a i
  · obtain ⟨R,cov⟩ := good
    obtain ⟨K,hK⟩ := intervals c pairs ub hL cov
    obtain ⟨u,hu⟩ := ub (total a L + 2*R)
    refine ⟨K+L+u,fun i j hi ij pair => ?_⟩
    have ai := c.mono (show u ≤ i by omega)
    let E : Del := fun k => k = i ∨ k = j
    let F : Del := fun k => D k ∨ k = j
    obtain ⟨s,hs⟩ := pair
    refine ⟨s+R, fun x hx => ?_⟩
    have base : ∀ y, rep (mask a E) j y → rep (mask a F) j (y+R) := by
      intro y hy
      have h : rep (mask a (fun k => k = i)) j y := by
        apply samePrefix _ hy
        intro k hk
        simp [mask,E,show k ≠ j by omega]
      have := upper h
      have := loss a i j ij
      apply samePrefix _ (hK j (by omega) (y+R) (by omega) (by omega))
      intro k hk
      by_cases h : D k <;> simp [mask,F,h,show k ≠ j by omega]
    have eq (k) (hk : j ≤ k) : mask a E k = mask a F k := by
      have hd : ¬ D k := fun d => by have := hL k d; omega
      simp [mask,E,F,hd,show k ≠ i by omega]
    have h := splice base eq (hs (x-R) (by omega))
    rwa [Nat.sub_add_cancel (by omega : R ≤ x)] at h
  · obtain ⟨u,tail⟩ := constantTail c ub
    exact ⟨L+u,fun i j hi ij _ => skipConstant hL tail (by omega) (by omega) good⟩

-- Uniformize any monotone cutoff on the finitely many subsets of [0,L).
private theorem uniform (L : Nat) (P : Del → Nat → Prop)
    (mono : ∀ D m n, m ≤ n → P D m → P D n)
    (ex : ∀ D, Bounded D → ∃ m, P D m) :
    ∃ m, ∀ D, (∀ i, D i → i < L) → P D m := by
  induction L generalizing P with
  | zero =>
    obtain ⟨m,hm⟩ := ex (fun _ => False) ⟨0,fun _ h => False.elim h⟩
    refine ⟨m,fun D hD => ?_⟩
    have eq : D = (fun _ => False) := by
      funext i
      exact propext ⟨fun hi => by have := hD i hi; omega, False.elim⟩
    rwa [eq]
  | succ k ih =>
    let add := fun (D : Del) (i : Nat) => D i ∨ i = k
    let Q := fun D m => P D m ∧ P (add D) m
    have step : ∀ D m n, m ≤ n → Q D m → Q D n :=
      fun _ _ _ h x => ⟨mono _ _ _ h x.1,mono _ _ _ h x.2⟩
    have both (D) (bd : Bounded D) : ∃ m, Q D m := by
      obtain ⟨u,hu⟩ := ex D bd
      obtain ⟨b,hb⟩ := bd
      have ba : Bounded (add D) := by
        refine ⟨b+k+1,fun i h => ?_⟩
        rcases h with d | e
        · have := hb i d; omega
        · omega
      obtain ⟨v,hv⟩ := ex _ ba
      exact ⟨u+v,mono _ _ _ (by omega) hu,mono _ _ _ (by omega) hv⟩
    obtain ⟨m,hm⟩ := ih Q step both
    refine ⟨m,fun D hD => ?_⟩
    let E := fun i => D i ∧ i < k
    have h := hm E (fun i hi => hi.2)
    by_cases hk : D k
    · have eq : D = add E := by
        funext i; apply propext
        change D i ↔ (D i ∧ i < k) ∨ i = k
        constructor
        · intro hi
          have := hD i hi
          by_cases e : i = k
          · exact .inr e
          · exact .inl ⟨hi,by omega⟩
        · rintro (hi | rfl)
          · exact hi.1
          · exact hk
      rw [eq]; exact h.2
    · apply (hm D _).1
      intro i hi
      have ne : i ≠ k := fun e => hk (e ▸ hi)
      have := hD i hi; omega

private theorem nextIndex (c : Complete a T) (pairs : LatePairs a) (L : Nat) :
    ∃ j, L < j ∧ ∀ D : Del, (∀ i, D i → i ≤ L) → Good a D →
      Good a (fun k => D k ∨ k = j) := by
  let P := fun (D : Del) (N : Nat) => Good a D →
    ∀ i j, N ≤ i → i < j → Good a (fun k => k = i ∨ k = j) →
      Good a (fun k => D k ∨ k = j)
  have ex (D) (bd : Bounded D) : ∃ m, P D m := by
    by_cases h : Good a D
    · obtain ⟨m,hm⟩ := transfer c pairs bd h
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun g => False.elim (h g)⟩
  obtain ⟨m,hm⟩ := uniform (L+1) P
    (fun _ _ _ h p g i j hi => p g i j (Nat.le_trans h hi)) ex
  obtain ⟨i,j,hi,ij,hp⟩ := pairs (m+L)
  exact ⟨j,by omega,fun D bd g => hm D (fun k hk => Nat.lt_succ_of_le (bd k hk))
    g i j (by omega) ij hp⟩

private theorem diagonal (c : Complete a T) (pairs : LatePairs a) : CommonTail a := by
  let step := fun L => Classical.choose (nextIndex c pairs L)
  let f : Nat → Nat := Nat.rec 0 (fun _ prev => step prev)
  have prop (t) : f t < f (t+1) ∧ ∀ D : Del, (∀ i, D i → i ≤ f t) → Good a D →
      Good a (fun k => D k ∨ k = f (t+1)) :=
    Classical.choose_spec (nextIndex c pairs (f t))
  have inc (i j) (lt : i < j) : f i < f j := by
    induction lt with
    | refl => exact (prop i).1
    | @step k _ ih => exact Nat.lt_trans ih (prop k).1
  have grows (t) : t ≤ f t := by
    induction t with
    | zero => omega
    | succ t ih => have := (prop t).1; omega
  refine ⟨f,inc,fun D bd g => ?_⟩
  obtain ⟨L,hL⟩ := bd
  refine ⟨L+1,fun F bf tail => ?_⟩
  obtain ⟨M,hM⟩ := bf
  let E := fun t i => D i ∨ (F i ∧ i ≤ f t)
  have success (t) (ht : L ≤ t) : Good a (E t) := by
    induction ht with
    | refl =>
      apply down g
      rintro i (d | ⟨fi,le⟩)
      · exact d
      obtain ⟨s,hs,rfl⟩ := tail i fi
      have := inc L s hs; omega
    | @step t ht ih =>
      have bound (i) (h : E t i) : i ≤ f t := by
        rcases h with d | h
        · exact Nat.le_trans (Nat.le_of_lt (hL i d)) (Nat.le_trans ht (grows t))
        · exact h.2
      apply down ((prop t).2 _ bound ih)
      rintro i (d | ⟨fi,le⟩)
      · exact .inl (.inl d)
      obtain ⟨s,_,rfl⟩ := tail i fi
      by_cases e : s = t+1
      · exact .inr (congrArg f e)
      have st : s ≤ t := by
        by_cases h : t+1 < s
        · exact False.elim (Nat.not_lt_of_ge le (inc (t+1) s h))
        omega
      have le' : f s ≤ f t := by
        by_cases h : s < t
        · exact Nat.le_of_lt (inc s t h)
        rw [show s = t by omega]; omega
      exact .inl (.inr ⟨fi,le'⟩)
  apply down (success (L+M) (by omega))
  rintro i (d | fi)
  · exact .inl d
  · have := hM i fi; have := grows (L+M)
    exact .inr ⟨fi,by omega⟩

private theorem many (c : Complete a T) (tail : CommonTail a) : LargeSets a := by
  obtain ⟨f,inc,hf⟩ := tail
  have empty : Good a (fun _ => False) := by
    have eq : mask a (fun _ => False) = a := by funext i; simp [mask]
    unfold Good; rw [eq]; exact ⟨T,c.covers⟩
  obtain ⟨s,hs⟩ := hf _ ⟨0,fun _ h => False.elim h⟩ empty
  intro n
  let F := fun i => ∃ t, t < n ∧ f (s+t) = i
  have bd : Bounded F := by
    refine ⟨f (s+n),?_⟩
    rintro i ⟨t,ht,rfl⟩
    exact inc _ _ (by omega)
  have g := hs F bd (by
    rintro i ⟨t,_,rfl⟩
    exact ⟨s+t,by omega,rfl⟩)
  exact ⟨F,bd,down g (fun _ h => .inr h),fun t => f (s+t),
    fun i hi => ⟨i,hi,rfl⟩,fun i j lt _ => inc _ _ (by omega)⟩

private theorem late (h : LargeSets a) : LatePairs a := by
  intro L
  obtain ⟨D,_,g,f,hf,inc⟩ := h (L+2)
  have grows (i) (hi : i < L+2) : i ≤ f i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := inc i (i+1) (by omega) hi
      have := ih (by omega)
      omega
  refine ⟨f L,f (L+1),grows L (by omega),inc _ _ (by omega) (by omega),down g ?_⟩
  rintro i (rfl | rfl) <;> exact hf _ (by omega)

/-- The three conditions of the sparse-pair theorem are equivalent.
All sets in CommonTail, including the newly deleted subset, are finite. -/
theorem sparse_pairs (c : Complete a T) :
    (LatePairs a ↔ LargeSets a) ∧ (LatePairs a ↔ CommonTail a) := by
  exact ⟨⟨fun h => many c (diagonal c h),late⟩,
    ⟨diagonal c,fun h => late (many c h)⟩⟩

end Sparse
end Erdos348

#print axioms Erdos348.Sparse.good_iff_sublists
#print axioms Erdos348.Sparse.transfer
#print axioms Erdos348.Sparse.sparse_pairs
