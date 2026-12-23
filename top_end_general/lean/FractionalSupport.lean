module
public import Laminar

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {w t : Finset V → ℚ} {L : Edges V}

def mass (G : Edges V) (t : Finset V → ℚ) (S : Finset V) := ∑ e ∈ boundary G S, t e
def supportG (G : Edges V) (t : Finset V → ℚ) := G.filter fun e => 0 < t e

def Fraction (G : Edges V) (X : Finset V) (t : Finset V → ℚ) :=
  (∀ e ∈ G, 0 ≤ t e) ∧
  (∀ x ∈ X, (∑ e ∈ G, if x ∈ e then t e else 0) = 1) ∧
  (∀ S ⊆ X, S.card % 2 = 1 → 1 ≤ mass G t S)

theorem fullFraction (g : Simple G) (v : verts G ⊆ X) (ev : X.card % 2 = 0)
    (p : Fractional G X (oddFamily X x) t) : Fraction G X t := by
  refine ⟨p.1,p.2.1,?_⟩
  intro S s o
  by_cases i : x ∈ S
  · have u := card_le_card s
    have j : X \ S ∈ oddFamily X x := oddMem.mpr ⟨sdiff_subset,by simp [i],
      by rw [card_sdiff_of_subset s]; omega⟩
    have h := p.2.2 _ j
    rw [complementBoundary g v] at h
    exact h
  exact p.2.2 _ (oddMem.mpr ⟨s,i,o⟩)

theorem massSum (G : Edges V) (t : Finset V → ℚ) (S : Finset V) :
    mass G t S = ∑ e ∈ G, t e * mu e S := by simp [mass,boundary,mu,sum_filter]

theorem vertexMass (p : Fraction G X t) (s : S ⊆ X) :
    ∑ e ∈ G, (∑ x ∈ S, if x ∈ e then t e else 0) = (S.card : ℚ) := by
  rw [sum_comm,sum_congr rfl (fun i j => p.2.1 i (s j))]
  simp

theorem oddEndpoint (m : Simple G) (all : verts G ⊆ X) (h : e ∈ G)
    (c : U ∈ oddBlocks G (X \ S)) (r : crosses U e) :
    ∃ x ∈ e, ∃ y ∈ e, x ∈ U ∧ y ∈ S ∧ x ≠ y := by
  have b := (memBlocks.mp (mem_filter.mp c).1).1
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (m _ h)
  rcases (pairCross n).mp r with ⟨i,j⟩|⟨i,j⟩
  · have z : y ∈ S := by_contra fun p => j (b.2 x i y
      (mem_sdiff.mpr ⟨all (memV.mpr ⟨_,h,by simp⟩),p⟩) ⟨n,h⟩)
    exact ⟨x,by simp,y,by simp,i,z,n⟩
  have z : x ∈ S := by_contra fun p => j (b.2 y i x
    (mem_sdiff.mpr ⟨all (memV.mpr ⟨_,h,by simp⟩),p⟩) (adjSym ⟨n,h⟩))
  exact ⟨y,by simp,x,by simp,i,z,n.symm⟩

theorem edgeBill (g : Simple G) (v : verts G ⊆ X) (p : Fraction G X t)
    (S : Finset V) (i : e ∈ G) :
    (∑ U ∈ oddBlocks (supportG G t) (X \ S), t e * mu e U) ≤
      ∑ x ∈ S, if x ∈ e then t e else 0 := by
  let H := supportG G t
  let C := oddBlocks H (X \ S)
  have a : Simple H := fun e h => g e (mem_filter.mp h).1
  have b : verts H ⊆ X := (vmono (filter_subset _ _)).trans v
  have nn := p.1 _ i
  by_cases w : e ∈ H
  · by_cases z : ∃ U ∈ C, crosses U e
    · obtain ⟨U,c,r⟩ := z
      obtain ⟨x,j,y,k,u,s,d⟩ := oddEndpoint a b w c r
      have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
        (by simp [insert_subset_iff,j,k]) (by rw [g _ i,card_pair d])
      rw [sum_eq_single_of_mem U c]
      · apply le_trans _ (single_le_sum
          (f := fun z => if z ∈ e then t e else (0 : ℚ)) (fun _ _ => by split <;> simp [nn]) s)
        simp [k,mu,r]
      intro T m ne
      have nx : x ∉ T := fun h => ne (blockEqual (memBlocks.mp (mem_filter.mp m).1)
        (memBlocks.mp (mem_filter.mp c).1) h u)
      have ny : y ∉ T := fun h => (mem_sdiff.mp ((memBlocks.mp (mem_filter.mp m).1).1.1 h)).2 s
      have no : ¬crosses T e := by rw [← eq,pairCross d]; simp [nx,ny]
      simp [mu,no]
    rw [sum_eq_zero (fun U c => by simp [mu,show ¬crosses U e from fun h => z ⟨_,c,h⟩])]
    exact sum_nonneg fun _ _ => by split <;> simp [nn]
  have h : t e = 0 := le_antisymm (le_of_not_gt (fun k => w (mem_filter.mpr ⟨i,k⟩))) nn
  simp [h]

theorem fractionalTutte (g : Simple G) (v : verts G ⊆ X) (p : Fraction G X t)
    (s : S ⊆ X) : (oddBlocks (supportG G t) (X \ S)).card ≤ S.card := by
  let C := oddBlocks (supportG G t) (X \ S)
  have k : (C.card : ℚ) ≤ (S.card : ℚ) := by
    calc
      _ = ∑ _ ∈ C, (1 : ℚ) := by simp
      _ ≤ ∑ U ∈ C, mass G t U := by
        apply sum_le_sum
        intro U j
        obtain ⟨a,b⟩ := mem_filter.mp j
        exact p.2.2 U ((memBlocks.mp a).1.1.trans sdiff_subset) b
      _ ≤ _ := by
        simp only [massSum]
        rw [sum_comm,← vertexMass p s]
        exact sum_le_sum (fun _ i => edgeBill g v p S i)
  exact_mod_cast k

theorem fractionalSupport (g : Simple G) (v : verts G ⊆ X) (p : Fraction G X t) :
    ∃ M, PM G X M ∧ ∀ e ∈ M, 0 < t e := by
  let H := supportG G t
  have d : X.card - 2*nu (inside H X) = 0 := by
    rw [← tutteBerge]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ i =>
      Nat.sub_eq_zero_of_le (fractionalTutte g v p (mem_powerset.mp i)) |>.le)
  obtain ⟨M,m⟩ := maximum (inside H X)
  obtain ⟨q,a⟩ := insideIff.mp m.toMatch
  exact ⟨M,⟨q.mono (filter_subset _ _),eq_of_subset_of_card_le a (by rw [q.count,m.size]; omega)⟩,
    fun _ j => (mem_filter.mp (q.sub j)).2⟩


theorem optimalFace {I J : Type} [Fintype I] {s : Finset J} {a : J → I → ℚ}
    {b u : I → ℚ} {c q : J → ℚ} (p : feasible s a b q) (n : ∀ i, 0 ≤ u i)
    (e : ∀ j ∈ s, lin u (a j) + c j = 0) (k : valLP s c q = lin u b)
    (f : J → ℚ) (eq : ∀ i, b i + (∑ j ∈ s, q j * a j i) = 0 →
      b i + (∑ j ∈ s, f j * a j i) = 0) : valLP s c q = valLP s c f := by
  have h (x : J → ℚ) :
      lin u (fun i => b i + ∑ j ∈ s, x j * a j i) = lin u b - valLP s c x := by
    rw [linSum,sum_congr rfl (show ∀ j ∈ s, x j * lin u (a j) = -(x j * c j) by
      intro j l; rw [eq_neg_of_add_eq_zero_left (e j l),mul_neg]),sum_neg_distrib]
    rw [sub_eq_add_neg,valLP]
  have t := h q
  rw [k,sub_self,lin] at t
  have r : lin u (fun i => b i + ∑ j ∈ s, f j * a j i) = 0 := by
    apply sum_eq_zero
    intro i j
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (n i) (p i))).mp t i j
    rcases mul_eq_zero.mp z with z|z
    · rw [z,zero_mul]
    exact mul_eq_zero_of_right _ (eq i z)
  rw [h] at r
  exact k.trans (sub_eq_zero.mp r)

theorem fracEdgeLe (g : Simple G) (v : verts G ⊆ X) (p : Fractional G X L t)
    (i : e ∈ G) : t e ≤ 1 := by
  obtain ⟨x,j⟩ := card_pos.mp (by rw [g _ i]; decide : 0 < e.card)
  have eq := p.2.1 x (v (memV.mpr ⟨_,i,j⟩))
  have b := single_le_sum (f := fun a => if x ∈ a then t a else (0 : ℚ))
    (fun a l => by split; exact p.1 _ l; exact le_rfl) i
  rw [eq,ite_eq_left j] at b
  exact b

theorem optFraction (g : Simple G) (v : verts G ⊆ X) (p : Fraction G X t)
    (w : Finset V → ℚ) (x : V) :
    ∃ q u, feasible G (colPM G X (oddFamily X x)) (rhsPM G X (oddFamily X x)) q ∧
      (∀ i, 0 ≤ u i) ∧
      (∀ e ∈ G, lin u (colPM G X (oddFamily X x) e) + w e = 0) ∧
      valLP G w q = lin u (rhsPM G X (oddFamily X x)) ∧ valLP G w t ≤ valLP G w q := by
  have f : Fractional G X (oddFamily X x) t :=
    ⟨p.1,p.2.1,fun _ h => p.2.2 _ (oddMem.mp h).1 (oddMem.mp h).2.2⟩
  have b (r) (q : Fractional G X (oddFamily X x) r) :
      valLP G w r ≤ ∑ e ∈ G, max (w e) 0 := by
    apply sum_le_sum
    intro e i
    have z := fracEdgeLe g v q i
    rcases le_total (w e) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (q.1 e i) h).trans (le_max_right _ _)
    exact (mul_le_of_le_one_left h z).trans (le_max_left _ _)
  obtain ⟨q,u,h,n,e,k⟩ := rationalDuality G _ _ w ⟨_,pmFeasible.mpr f⟩
    ⟨_,fun r a => b r (pmFeasible.mp a)⟩
  exact ⟨q,u,h,n,e,k,(weakDuality (pmFeasible.mpr f) n e).trans_eq k.symm⟩

theorem massSingle (g : Simple G) (p : Fraction G X t) (i : x ∈ X) :
    mass G t {x} = 1 := by
  rw [mass,boundary,sum_filter,← p.2.1 x i]
  exact sum_congr rfl fun e j => by
    rw [singletonCross (g _ j)]; by_cases h : x ∈ e <;> simp [h]

theorem pmVecValue (m : Match G M) (w : Finset V → ℚ) :
    valLP G w (pmVec M) = ∑ e ∈ M, w e := by
  unfold valLP
  simp only [pmVec,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr m.sub]

theorem activeRows {q : Finset V → ℚ} (_p : Fractional G X L q)
    (f : Fractional G X L t)
    (edge : ∀ e ∈ G, q e = 0 → t e = 0)
    (cut : ∀ S ∈ L, mass G q S = 1 → mass G t S = 1) :
    ∀ i, rhsPM G X L i + (∑ e ∈ G, q e * colPM G X L e i) = 0 →
      rhsPM G X L i + (∑ e ∈ G, t e * colPM G X L e i) = 0 := by
  rintro (x|x|S|e) a
  · have z : ∑ e ∈ G, t e * colPM G X L e (.inl x) =
        -(∑ e ∈ G, if x.val ∈ e then t e else 0) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e _ => by simp [colPM]; split <;> simp
    rw [z,f.2.1 _ x.2,rhsPM]; simp
  · simp [rhsPM,colPM,f.2.1 _ x.2]
  · have h (u : Finset V → ℚ) : ∑ e ∈ G, u e * colPM G X L e (.inr (.inr (.inl S))) =
        mass G u S.val := by simp [colPM,mass,boundary,sum_filter]
    rw [rhsPM,h] at a
    rw [rhsPM,h,cut S S.2 (by linarith)]
    simp
  · simp [colPM,rhsPM] at a ⊢
    exact edge _ e.2 a

theorem strictFacePM (g : Simple G) (v : verts G ⊆ X) (ev : X.card % 2 = 0)
    (p : Fractional G X (oddFamily X x) t)
    (u : PMRow G X (oddFamily X x) → ℚ) (n : ∀ i, 0 ≤ u i)
    (k : ∀ e ∈ G, lin u (colPM G X (oddFamily X x) e) + w e = 0)
    (eq : valLP G w t = lin u (rhsPM G X (oddFamily X x)))
    (strict : ∀ S ∈ oddFamily X x, 3 ≤ S.card → 3 ≤ (X \ S).card → mass G t S ≠ 1) :
    ∃ M, PM G X M ∧ valLP G w t = ∑ e ∈ M, w e := by
  have h := fullFraction g v ev p
  obtain ⟨M,m,c⟩ := fractionalSupport g v h
  have f : Fractional G X (oddFamily X x) (pmVec M) :=
    vecPM m (fun _ i => ⟨(oddMem.mp i).1,(oddMem.mp i).2.2⟩)
  refine ⟨M,m,?_⟩
  rw [← pmVecValue m.1]
  apply optimalFace (pmFeasible.mpr p) n k eq
  apply activeRows p f
  · intro e _ z
    have ne : e ∉ M := fun j => (c _ j).ne' z
    simp [pmVec,ne]
  intro S i z
  obtain ⟨s,_,o⟩ := oddMem.mp i
  have b : ¬(3 ≤ S.card ∧ 3 ≤ (X \ S).card) := fun h => strict S i h.1 h.2 z
  have r := card_sdiff_of_subset s
  have a := card_le_card s
  have small : S.card = 1 ∨ (X \ S).card = 1 := by omega
  rcases small with l|l
  · obtain ⟨y,rfl⟩ := card_eq_one.mp l
    exact massSingle g (fullFraction g v ev f) (s (mem_singleton_self _))
  obtain ⟨y,rw'⟩ := card_eq_one.mp l
  rw [mass,← complementBoundary g v S,rw']
  exact massSingle g (fullFraction g v ev f)
    ((mem_sdiff.mp (rw'.symm ▸ mem_singleton_self y : y ∈ X \ S)).1)

end General
