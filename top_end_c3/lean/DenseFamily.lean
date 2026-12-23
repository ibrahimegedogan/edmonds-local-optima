module
public import BarrierFamily

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

def DenseFamily (G : Edges V) (X R : Finset V) (C : Edges V) :=
  BarrierFamily G X R C ∧ ∀ S, S ⊂ R → S.Nonempty → S.card < (touches G C S).card

theorem fewerRows (w : BarrierFamily G X R C) (_s : S ⊆ R) :
    C \ touches G C S ⊆ oddBlocks G (X \ (R \ S)) := by
  intro Q i
  obtain ⟨a,b⟩ := mem_sdiff.mp i
  have h := w.2.1 a
  apply blockChange h ((oddClosed h).1.trans (sdiff_subset_sdiff (Subset.refl _) sdiff_subset))
  intro x j y t e
  obtain ⟨u,n⟩ := mem_sdiff.mp t
  exact mem_sdiff.mpr ⟨u,fun r => b (mem_filter.mpr
    ⟨a,y,by by_contra k; exact n (mem_sdiff.mpr ⟨r,k⟩),x,j,adjSym e⟩)⟩

theorem familyDense (p : HasPM G X) (w : BarrierFamily G X R C) :
    ∃ D P, DenseFamily G X D P ∧ P ⊆ C := by
  induction R using Finset.strongInductionOn generalizing C with
  | _ R ih =>
    by_cases ok : ∀ S, S ⊂ R → S.Nonempty → S.card < (touches G C S).card
    · exact ⟨R,C,⟨w,ok⟩,Subset.refl _⟩
    push Not at ok
    obtain ⟨S,s,n,h⟩ := ok
    have a := fewerRows w s.1
    have t := (card_le_card a).trans (oddBudget p (sdiff_subset.trans w.1))
    have d := card_lt_card s
    rw [card_sdiff_of_subset (show touches G C S ⊆ C from filter_subset _ _),
      w.2.2.1,card_sdiff_of_subset s.1] at t
    have b := card_pos.mpr n
    have e : (R \ S).card = R.card - S.card := card_sdiff_of_subset s.1
    have l : R \ S ⊂ R := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨x,j⟩ := n
      exact ⟨_,s.1 j,by simp [j]⟩)
    obtain ⟨D,P,q,k⟩ := ih _ l ⟨sdiff_subset.trans w.1,a,by
      rw [card_sdiff_of_subset (show touches G C S ⊆ C from filter_subset _ _),w.2.2.1]; omega,
      fun _ i => w.2.2.2.1 _ (mem_sdiff.mp i).1,card_pos.mp (by omega)⟩
    exact ⟨D,P,q,k.trans sdiff_subset⟩

theorem denseAssign (w : DenseFamily G X R C) (i : x ∈ R)
    (q : Q ∈ C) (j : y ∈ Q) (e : adj G x y) :
    ∃ f, Assignment G R C f ∧ f x = Q := by
  have hall (S) (s : S ⊆ R.erase x) : S.card ≤ (touches G (C.erase Q) S).card := by
    by_cases n : S.Nonempty
    · have t := w.2 S ⟨s.trans (erase_subset _ _),fun h =>
        notMem_erase _ _ (s (h i))⟩ n
      have eq : touches G (C.erase Q) S = (touches G C S).erase Q := by
        ext; simp [touches]; tauto
      rw [eq]
      by_cases j : Q ∈ touches G C S
      · rw [card_erase_of_mem j]; omega
      rw [erase_eq_of_notMem j]
      omega
    simp [not_nonempty_iff_eq_empty.mp n]
  obtain ⟨f,r,a⟩ := rowHall _ hall
  refine ⟨fun v => if v = x then Q else f v,⟨?_,?_⟩,by simp⟩
  · intro u b v c h
    have z (u) (l : u ∈ R) (n : u ≠ x) := (mem_erase.mp (a u (mem_erase.mpr ⟨n,l⟩)).1).1
    dsimp only at h
    split_ifs at h with p q1 q2
    · exact p.trans q1.symm
    · exact (z _ c q1 h.symm).elim
    · exact (z _ b p h).elim
    exact r (mem_erase.mpr ⟨p,b⟩) (mem_erase.mpr ⟨q2,c⟩) h
  intro z k
  dsimp only
  split
  next p => exact ⟨q,_,j,p.symm ▸ e⟩
  next n =>
    obtain ⟨b,t⟩ := a z (mem_erase.mpr ⟨n,k⟩)
    exact ⟨(mem_erase.mp b).2,t⟩

theorem denseSet (w : BarrierFamily G X R C) :
    verts C ⊆ X \ R ∧ blocks G (verts C) = C := by
  have r := subColumns (G := G) (X := X \ R) (C := C)
    (fun _ a => (mem_filter.mp (w.2.1 a)).1)
  exact ⟨r.1.1,r.2⟩

theorem denseContact (p : HasPM G X) (w : DenseFamily G X R C) (i : x ∈ R)
    (q : Q ∈ C) (j : y ∈ Q) (e : adj G x y) :
    ∃ M, PM G X M ∧ {x,y} ∈ M ∧ ∃ F ⊆ M, PM G (Q.erase y) F := by
  obtain ⟨f,⟨r,t⟩,eq⟩ := denseAssign w i q j e
  obtain ⟨s,b⟩ := denseSet w.1
  have a := w.1.2.2.2.1
  have pieces (v) (u : v ∈ R) : ∃ M, PM G (insert v (f v)) M ∧
      (v = x → {x,y} ∈ M ∧ ∃ F ⊆ M, PM G (Q.erase y) F) := by
    have n : v ∉ f v := fun k => (mem_sdiff.mp (s (memV.mpr ⟨_,(t v u).1,k⟩))).2 u
    by_cases h : v = x
    · subst v
      rw [eq] at n ⊢
      obtain ⟨M,m⟩ := (a _ q).2 _ j
      have z : insert x Q \ {x,y} = Q.erase y := by ext; simp; grind
      exact ⟨_,pmInsert (M := M) e (by simp) (by simp [j]) (by rwa [z]),
        fun _ => ⟨mem_insert_self _ _,M,subset_insert _ _,m⟩⟩
    obtain ⟨l,z,k,d⟩ := t v u
    obtain ⟨M,m⟩ := (a _ l).2 _ k
    have zt : insert v (f v) \ {v,z} = (f v).erase z := by ext; simp; grind
    exact ⟨_,pmInsert (M := M) d (by simp) (by simp [k]) (by rwa [zt]),fun g => (h g).elim⟩
  choose! L pm keep using pieces
  have sep (u) (j : u ∈ R) (v) (k : v ∈ R) (n : u ≠ v) :
      Disjoint (insert u (f u)) (insert v (f v)) := by
    apply disjoint_left.mpr
    intro z a l
    rcases mem_insert.mp a with h|h <;> rcases mem_insert.mp l with m|m
    · exact n (h.symm.trans m)
    · exact (mem_sdiff.mp (s (memV.mpr ⟨_,(t _ k).1,m⟩))).2 (h.symm ▸ j)
    · exact (mem_sdiff.mp (s (memV.mpr ⟨_,(t _ j).1,h⟩))).2 (m.symm ▸ k)
    exact n (r j k (blockEqual (memBlocks.mp (b.symm ▸ (t _ j).1 : f u ∈ blocks G (verts C)))
      (memBlocks.mp (b.symm ▸ (t _ k).1 : f v ∈ blocks G (verts C))) h m))
  have m := mergeOn _ _ L pm sep
  have sur : R.image f = C := eq_of_subset_of_card_le (image_subset_iff.mpr fun _ k => (t _ k).1)
    (by rw [card_image_iff.mpr r,w.1.2.2.1])
  have eq' : R.biUnion (fun u => insert u (f u)) = R ∪ verts C := by
    rw [← sur]
    ext u
    simp only [memV,mem_biUnion,mem_insert,mem_union,mem_image]
    grind
  rw [eq'] at m
  obtain ⟨N,l⟩ := familyRest p w.1
  have h := joinPM m l disjoint_sdiff
  rw [Finset.union_sdiff_of_subset (union_subset w.1.1 (s.trans sdiff_subset))] at h
  obtain ⟨d,F,u,g⟩ := keep _ i rfl
  have inc : L x ⊆ R.biUnion L ∪ N :=
    fun _ k => mem_union_left _ (mem_biUnion.mpr ⟨_,i,k⟩)
  exact ⟨_,h,inc d,F,u.trans inc,g⟩

end C3
