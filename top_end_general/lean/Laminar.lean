module
public import MatchingLP
public import Ports

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {L : Edges V} {w zt : Finset V → ℚ} {pot : V → ℚ}

def spread (X S : Finset V) : ℚ := S.card * ((X \ S).card : ℚ)

abbrev ZRow (G L : Edges V) := Option (Option (G ⊕ L))

def zCol (G L : Edges V) (S : Finset V) : ZRow G L → ℚ
  | none => 1
  | some none => -1
  | some (some (.inl e)) => if crosses S e.val then -1 else 0
  | some (some (.inr T)) => if S = T.val then 1 else 0

def zRhs (G L : Edges V) (w : Finset V → ℚ) (pot : V → ℚ) (c : ℚ) : ZRow G L → ℚ
  | none => -c
  | some none => c
  | some (some (.inl e)) => (∑ i ∈ e.val, pot i) - w e.val
  | some (some (.inr _)) => 0

theorem zFeasible {c : ℚ} :
    feasible L (zCol G L) (zRhs G L w pot c) zt ↔
    (∑ S ∈ L, zt S) = c ∧ (∀ S ∈ L, 0 ≤ zt S) ∧ ∀ e ∈ G, 0 ≤ slack L w pot zt e := by
  have h (e : G) :
      (∑ S ∈ L, zt S * zCol G L S (some (some (.inl e)))) = -loadCut L zt e.val := by
    unfold loadCut
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun S _ => by simp [zCol]; split <;> simp
  constructor
  · intro d
    refine ⟨?_,?_,?_⟩
    · have a := d none
      have b := d (some none)
      simp [zRhs,zCol,sum_neg_distrib] at a b
      linarith
    · intro S j
      simpa [zRhs,zCol,j] using d (some (some (.inr ⟨S,j⟩)))
    intro e i
    have u := d (some (some (.inl ⟨e,i⟩)))
    rw [zRhs,h] at u
    unfold slack; linarith
  rintro ⟨r,n,d⟩ (_|(_|(e|S)))
  · simp [zRhs,zCol,r]
  · simp [zRhs,zCol,sum_neg_distrib,r]
  · rw [zRhs,h]
    have := d e.val e.2
    unfold slack at this
    linarith
  simpa [zRhs,zCol] using n _ S.2

def costZ (X : Finset V) (L : Edges V) (z : Finset V → ℚ) := ∑ S ∈ L, z S * spread X S

theorem minSpread (d : Dual G X L w pot zt) :
    ∃ u, Dual G X L w pot u ∧ tau X L pot u = tau X L pot zt ∧
      ∀ v, Dual G X L w pot v → tau X L pot v = tau X L pot u →
        costZ X L u ≤ costZ X L v := by
  let B := zRhs G L w pot (∑ S ∈ L, zt S)
  let c := fun S => -spread X S
  have f : feasible L (zCol G L) B zt := zFeasible.mpr
    ⟨rfl,fun _ i => (d.1 _ i).2.2,fun _ j => (d.2 _ j).2⟩
  have bound (v) (h : feasible L (zCol G L) B v) : valLP L c v ≤ 0 := by
    apply sum_nonpos
    intro S j
    exact mul_nonpos_of_nonneg_of_nonpos ((zFeasible.mp h).2.1 _ j)
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  obtain ⟨u,r,p,n,e,k⟩ := rationalDuality L (zCol G L) B c ⟨_,f⟩ ⟨0,bound⟩
  obtain ⟨eq,t,q⟩ := zFeasible.mp p
  refine ⟨u,⟨fun _ j => ⟨(d.1 _ j).1,(d.1 _ j).2.1,t _ j⟩,
    fun _ j => ⟨(d.2 _ j).1,q _ j⟩⟩,by rw [tau,tau,eq],?_⟩
  intro v h val
  unfold tau at val
  have l : feasible L (zCol G L) B v := zFeasible.mpr
    ⟨by linarith,fun _ i => (h.1 _ i).2.2,fun _ j => (h.2 _ j).2⟩
  have b := weakDuality l n e
  rw [← k] at b
  simpa [valLP,c,costZ,sum_neg_distrib] using b

def oddFamily (X : Finset V) (x : V) :=
  X.powerset.filter fun S => x ∉ S ∧ S.card % 2 = 1

theorem oddMem : S ∈ oddFamily X x ↔ S ⊆ X ∧ x ∉ S ∧ S.card % 2 = 1 := by
  simp [oddFamily]

def mu (e S : Finset V) : ℚ := if crosses S e then 1 else 0

theorem uncrossIndicators (p : e.card = 2) (S T : Finset V) :
    mu e (S ∩ T) + mu e (S ∪ T) ≤ mu e S + mu e T ∧
    mu e (S \ T) + mu e (T \ S) ≤ mu e S + mu e T := by
  obtain ⟨a,b,r,rfl⟩ := card_eq_two.mp p
  unfold mu
  simp only [pairCross r,mem_inter,mem_union,mem_sdiff]
  by_cases i : a ∈ S <;> by_cases j : a ∈ T <;> by_cases k : b ∈ S <;> by_cases l : b ∈ T <;>
    simp [i,j,k,l]


theorem spreadEq (s : S ⊆ X) :
    spread X S = (S.card : ℚ) * (X.card - (S.card : ℚ)) := by
  rw [spread,card_sdiff_of_subset s,Nat.cast_sub (card_le_card s)]

theorem uncross (i : x ∈ X) (s : S ∈ oddFamily X x) (t : T ∈ oddFamily X x)
    (u : ¬S ⊆ T) (v : ¬T ⊆ S) (d : ¬Disjoint S T) :
    ∃ A ∈ oddFamily X x, ∃ B ∈ oddFamily X x,
      spread X A + spread X B < spread X S + spread X T ∧
      ∀ e, e.card = 2 → mu e A + mu e B ≤ mu e S + mu e T := by
  obtain ⟨sx,xs,so⟩ := oddMem.mp s
  obtain ⟨tx,xt,to'⟩ := oddMem.mp t
  have l := union_subset sx tx
  have q := card_union_add_card_inter S T
  have a := card_sdiff_add_card_inter S T
  have b := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at b
  have h : ((S ∪ T).card : ℚ) = S.card + T.card - ((S ∩ T).card : ℚ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast q
  by_cases odd : (S ∩ T).card % 2 = 1
  · have w : S ∩ T ⊆ X := inter_subset_left.trans sx
    refine ⟨S ∩ T,oddMem.mpr ⟨w,by simp [xs],odd⟩,
      S ∪ T,oddMem.mpr ⟨l,by simp [xs,xt],by omega⟩,?_,fun e p => (uncrossIndicators p S T).1⟩
    have cs := card_lt_card (show S ∩ T ⊂ S from
      ⟨inter_subset_left,fun k => u (k.trans inter_subset_right)⟩)
    have ct := card_lt_card (show S ∩ T ⊂ T from
      ⟨inter_subset_right,fun k => v (k.trans inter_subset_left)⟩)
    have rs : ((S ∩ T).card : ℚ) < S.card := by exact_mod_cast cs
    have rt : ((S ∩ T).card : ℚ) < T.card := by exact_mod_cast ct
    rw [spreadEq w,spreadEq l,spreadEq sx,spreadEq tx,h]
    linarith [mul_pos (sub_pos.mpr rs) (sub_pos.mpr rt)]
  have w : S \ T ⊆ X := sdiff_subset.trans sx
  have z : T \ S ⊆ X := sdiff_subset.trans tx
  refine ⟨_,oddMem.mpr ⟨w,by simp [xs],by omega⟩,_,oddMem.mpr ⟨z,by simp [xt],by omega⟩,
    ?_,fun e p => (uncrossIndicators p S T).2⟩
  have ca : ((S \ T).card : ℚ) = S.card - ((S ∩ T).card : ℚ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast a
  have cb : ((T \ S).card : ℚ) = T.card - ((S ∩ T).card : ℚ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast b
  have ci : 0 < ((S ∩ T).card : ℚ) := by
    obtain ⟨y,p,r⟩ := not_disjoint_iff.mp d
    exact_mod_cast card_pos.mpr (show (S ∩ T).Nonempty from ⟨y,mem_inter.mpr ⟨p,r⟩⟩)
  have cu : ((S ∪ T).card : ℚ) < X.card := by
    exact_mod_cast card_lt_card (show S ∪ T ⊂ X from
      ⟨l,fun r => (mem_union.mp (r i)).elim xs xt⟩)
  rw [spreadEq w,spreadEq z,spreadEq sx,spreadEq tx,ca,cb]
  rw [h] at cu
  linarith [mul_pos ci (sub_pos.mpr cu)]

def shiftMass (v : Finset V → ℚ) (r : ℚ) (S T A B : Finset V) (U : Finset V) :=
  v U - (if U = S then r else 0) - (if U = T then r else 0) +
    (if U = A then r else 0) + (if U = B then r else 0)

variable {U₁ U₂ : Finset V}

theorem shiftLin (s : S ∈ L) (t : T ∈ L) (a : U₁ ∈ L) (b : U₂ ∈ L)
    (v f : Finset V → ℚ) (r : ℚ) :
    ∑ U ∈ L, shiftMass v r S T U₁ U₂ U * f U =
      (∑ U ∈ L, v U * f U) + r * (f U₁ + f U₂ - (f S + f T)) := by
  simp [shiftMass,add_mul,sub_mul,ite_mul,sum_add_distrib,sum_sub_distrib,s,t,a,b]
  ring

theorem loadAsSum (L : Edges V) (v : Finset V → ℚ) (e : Finset V) :
    loadCut L v e = ∑ U ∈ L, v U * mu e U := by simp [mu,loadCut]

theorem swapDual (g : Simple G) (d : Dual G X L w pot zt)
    (s : S ∈ L) (t : T ∈ L) (a : U₁ ∈ L) (b : U₂ ∈ L) (ne : S ≠ T)
    (pos : 0 < zt S) (pos' : 0 < zt T)
    (cuts : ∀ e, e.card = 2 → mu e U₁ + mu e U₂ ≤ mu e S + mu e T)
    (down : spread X U₁ + spread X U₂ < spread X S + spread X T) :
    ∃ u, Dual G X L w pot u ∧ tau X L pot u = tau X L pot zt ∧
      costZ X L u < costZ X L zt := by
  let r := min (zt S) (zt T)
  have p : 0 < r := lt_min pos pos'
  refine ⟨shiftMass zt r S T U₁ U₂,⟨?_,?_⟩,?_,?_⟩
  · intro U j
    obtain ⟨k,o,h⟩ := d.1 U j
    have rs : r ≤ zt S := min_le_left _ _
    have rt : r ≤ zt T := min_le_right _ _
    refine ⟨k,o,?_⟩
    have l : 0 ≤ zt U - (if U = S then r else 0) - (if U = T then r else 0) := by
      split <;> split <;> subst_vars <;> first | contradiction | linarith
    exact add_nonneg (add_nonneg l (by split <;> linarith)) (by split <;> linarith)
  · intro e i
    obtain ⟨k,h⟩ := d.2 _ i
    refine ⟨k,?_⟩
    rw [slack,loadAsSum,shiftLin s t a b]
    rw [slack,loadAsSum] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr (cuts e (g e i)))]
  · have h := shiftLin s t a b zt (fun _ => 1) r
    simp only [mul_one,sub_self,mul_zero,add_zero] at h
    rw [tau,tau,h]
  rw [costZ,costZ,shiftLin s t a b]
  linarith [mul_neg_of_pos_of_neg p (sub_neg.mpr down)]


theorem laminarSupport (g : Simple G) (i : x ∈ X)
    (d : Dual G X (oddFamily X x) w pot zt) :
    ∃ L u, Dual G X L w pot u ∧ tau X L pot u = tau X (oddFamily X x) pot zt ∧
      Laminar L ∧ ∀ S ∈ L, x ∉ S := by
  obtain ⟨u,h,t,m⟩ := minSpread d
  let R := oddFamily X x
  let P := R.filter fun S => u S ≠ 0
  have eq (f : Finset V → ℚ) (q : ∀ S, u S = 0 → f S = 0) :
      ∑ S ∈ P, f S = ∑ S ∈ R, f S := by
    apply sum_subset (filter_subset _ _)
    intro S j l
    exact q _ (by_contra fun a => l (mem_filter.mpr ⟨j,a⟩))
  have e := eq u (fun _ v => v)
  have l (y) : loadCut P u y = loadCut R u y := by
    apply eq
    intro U v; simp [v]
  refine ⟨P,u,⟨fun _ j => h.1 _ (mem_filter.mp j).1,?_⟩,?_,?_,
    fun _ j => (oddMem.mp (mem_filter.mp j).1).2.1⟩
  · intro e j
    exact ⟨(h.2 e j).1,by rw [slack,l]; exact (h.2 e j).2⟩
  · rw [tau,e]; exact t
  intro S j T k
  obtain ⟨s,ps⟩ := mem_filter.mp j
  obtain ⟨r,pt⟩ := mem_filter.mp k
  by_contra! f
  obtain ⟨a,b,c⟩ := f
  obtain ⟨A,ia,B,ib,down,cuts⟩ := uncross i s r a b c
  obtain ⟨v,pv,tv,cv⟩ := swapDual g h s r ia ib (fun z => a z.subset)
    (lt_of_le_of_ne (h.1 S s).2.2 (Ne.symm ps)) (lt_of_le_of_ne (h.1 T r).2.2 (Ne.symm pt))
    cuts down
  exact cv.not_ge (m v pv tv)

def lower (pot : V → ℚ) (x : V) (r : ℚ) (y : V) := pot y - (if y = x then r else 0)

theorem lowerSum (pot : V → ℚ) (S : Finset V) (x : V) (r : ℚ) :
    (∑ y ∈ S, lower pot x r y) = (∑ y ∈ S, pot y) - (if x ∈ S then r else 0) := by
  simp [lower,sum_sub_distrib]

theorem singletonCross (a : e.card = 2) : crosses {x} e ↔ x ∈ e := by
  obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp a
  rw [pairCross n]
  simp
  grind

theorem absorb (i : S ∈ L) (j : x ∈ X)
    (d : Dual G X L w pot zt) (q : ∀ e ∈ G, crosses S e ↔ x ∈ e) :
    Dual G X (L.erase S) w (lower pot x (zt S)) zt ∧
      tau X (L.erase S) (lower pot x (zt S)) zt = tau X L pot zt := by
  refine ⟨⟨fun _ p => d.1 _ (mem_erase.mp p).2,?_⟩,?_⟩
  · intro e r
    obtain ⟨k,h⟩ := d.2 _ r
    refine ⟨k,?_⟩
    have u := sum_erase_add _ (fun T => if crosses T e then zt T else 0) i
    rw [q _ r] at u
    rw [slack,lowerSum,loadCut]
    rw [slack,loadCut,← u,add_comm (∑ T ∈ L.erase S, if crosses T e then zt T else 0),
      ← sub_sub] at h
    by_cases j : x ∈ e <;> simp only [j,ite_true,ite_false] at h ⊢ <;> exact h
  rw [tau,tau,lowerSum,ite_eq_left j]
  linarith [sum_erase_add _ zt i]

theorem stripSmall (g : Simple G) (all : verts G ⊆ X) (p : HasPM G X)
    (d : Dual G X L w pot zt) (l : Laminar L) (r : ∀ S ∈ L, x ∉ S) :
    ∃ A y, Dual G X A w y zt ∧ tau X A y zt = tau X L pot zt ∧ Reduced X A x := by
  induction L using Finset.strongInductionOn generalizing pot with
  | _ L ih =>
    by_cases h : ∀ S ∈ L, 3 ≤ S.card ∧ 3 ≤ (X \ S).card
    · exact ⟨_,_,d,rfl,l,fun S i => ⟨r S i,h S i⟩⟩
    push Not at h
    obtain ⟨S,i,b⟩ := h
    obtain ⟨s,o,_⟩ := d.1 _ i
    obtain ⟨M,m⟩ := p
    have even := m.1.count
    rw [m.2] at even
    have small : S.card = 1 ∨ (X \ S).card = 1 := by
      have t := card_sdiff_of_subset s
      have := card_le_card s
      omega
    have t : ∃ y ∈ X, ∀ e ∈ G, crosses S e ↔ y ∈ e := by
      rcases small with a|a
      · obtain ⟨y,rfl⟩ := card_eq_one.mp a
        exact ⟨_,s (mem_singleton_self _),fun _ j => singletonCross (g _ j)⟩
      obtain ⟨y,u⟩ := card_eq_one.mp a
      refine ⟨y,(mem_sdiff.mp (u.symm ▸ mem_singleton_self y : y ∈ X \ S)).1,?_⟩
      intro e j
      have eq := complementBoundary g all S
      rw [u] at eq
      have q : e ∈ boundary G {y} ↔ e ∈ boundary G S := by rw [eq]
      simpa [boundary,j,singletonCross (g _ j)] using q.symm
    obtain ⟨y,j,q⟩ := t
    obtain ⟨v,k⟩ := absorb i j d q
    obtain ⟨A,w,h,e,a⟩ := ih _ (erase_ssubset i) v
      (fun _ u _ t => l _ (mem_erase.mp u).2 _ (mem_erase.mp t).2)
      (fun _ u => r _ (mem_erase.mp u).2)
    exact ⟨A,w,h,e.trans k,a⟩


theorem reducedDual (g : Simple G) (all : verts G ⊆ X) (p : HasPM G X)
    (i : x ∈ X) (nn : ∀ e ∈ G, 0 ≤ w e) {B : ℚ}
    (bound : ∀ t, Fractional G X (oddFamily X x) t → valLP G w t ≤ B) :
    ∃ L y z, Reduced X L x ∧ Dual G X L w y z ∧ tau X L y z ≤ B := by
  have odd (S) (k : S ∈ oddFamily X x) := And.intro (oddMem.mp k).1 (oddMem.mp k).2.2
  obtain ⟨u,v,_,d,_,_,a⟩ := matchingDuality p all odd nn bound
  obtain ⟨R,w',r,q,l,b⟩ := laminarSupport g i d
  obtain ⟨T,u',d',eq,t⟩ := stripSmall g all p r l b
  exact ⟨_,_,_,t,d',by rw [eq,q]; exact a⟩

def IntegralPM (G : Edges V) (X : Finset V) (x : V) :=
  ∀ w : Finset V → ℚ, ∀ t, Fractional G X (oddFamily X x) t →
    ∃ F, PM G X F ∧ valLP G w t ≤ ∑ e ∈ F, w e

theorem dualScore (g : Simple G) (all : verts G ⊆ X) (p : HasPM G X)
    (i : x ∈ X) (int : IntegralPM G X x) (ok : ScoreOne G X M) :
    ∃ L y z, Reduced X L x ∧ Dual G X L (pmVec M) y z ∧ tau X L y z ≤ 1 := by
  apply reducedDual g all p i (fun _ _ => by unfold pmVec; split <;> simp)
  intro t f
  obtain ⟨F,q,a⟩ := int (pmVec M) t f
  apply a.trans
  unfold pmVec
  rw [← sum_filter,filter_mem_eq_inter]
  simpa using (show ((F ∩ M).card : ℚ) ≤ 1 by exact_mod_cast (scoreIff.mp ok F q))

theorem bicriticalViaIntegrality (g : Simple G) (all : verts G ⊆ X) (p : HasPM G X)
    (bc : Bicritical G X) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (int : IntegralPM G X x) (m : PM G (X \ {x,y}) M)
    (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S) :
    X.card ≤ 8 := by
  obtain ⟨L,u,z,l,d,v⟩ := dualScore g all p i int ok
  exact bicriticalSlice m i j r p bc d (fun e t => by simp [pmVec,t]) v l ns

end General
