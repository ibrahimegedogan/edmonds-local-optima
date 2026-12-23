module
public import ColumnCounts

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {R Z : Finset V} {C : Edges V}

theorem sameRows (p : Elementary G X) (i : x ∈ X) (h : y ∈ rows G X x) :
    rows G X y = rows G X x := by
  have j := (rowBarrier p.1 i).1 h
  have xy := (onComponent p.1 p.2 (Subset.refl _) i j).mpr h
  have yx : incompatible G X y x := by unfold incompatible; rw [pair_comm,eq_comm]; exact xy
  ext z
  by_cases k : z ∈ X
  · rw [← onComponent p.1 p.2 (Subset.refl _) i k,← onComponent p.1 p.2 (Subset.refl _) j k]
    exact ⟨incompatibleTrans p.1 p.2 (Subset.refl _) i j k xy,
      incompatibleTrans p.1 p.2 (Subset.refl _) j i k yx⟩
  exact iff_of_false (fun l => k ((rowBarrier p.1 j).1 l)) (fun l => k ((rowBarrier p.1 i).1 l))

theorem strictRows (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (sub : S ⊂ R) (ne : S.Nonempty) :
    S.card < (touches G (blocks G (X \ R)) S).card := by
  obtain ⟨y,j,k⟩ := not_subset.mp sub.2
  rw [r] at j
  have v := (rowBarrier p.1 i).1 j
  have q := r.trans (sameRows p i j).symm
  have b : S ⊆ Bset G (X.erase y) := fun z h =>
    (mem_insert.mp (q ▸ sub.1 h : z ∈ rows G X y)).resolve_left (fun eq => k (eq ▸ h))
  rw [q,(elementaryColumns p v).1]
  exact strictSurplus b ne

def Contact (G : Edges V) (x : V) (U : Finset V) := ∃ y ∈ U, adj G x y

theorem diagonalAt (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (c : C = blocks G (X \ R)) (v : a ∈ R) (j : U ∈ C) (aU : Contact G a U) :
    ∃ f : R → Finset V, Function.Injective f ∧ (∀ b, f b ∈ C ∧ Contact G b.val (f b)) ∧
      f ⟨a,v⟩ = U := by
  have ar : R = rows G X a := r.trans (sameRows p i (r ▸ v)).symm
  have av := (rowBarrier p.1 i).1 (r ▸ v)
  have eq := (elementaryColumns p av).1
  rw [← ar] at eq
  have sub : R.erase a ⊆ Bset G (X.erase a) := by
    intro b l
    obtain ⟨n,t⟩ := mem_erase.mp l
    exact (mem_insert.mp (ar ▸ t : b ∈ rows G X a)).resolve_left n
  obtain ⟨g,inj,h⟩ := rowAvoid sub U
  rw [← eq,← c] at h
  let f (b : R) := if b.val = a then U else g b.val
  have avoid (b : R) (n : b.val ≠ a) := mem_erase.mp (h _ (mem_erase.mpr ⟨n,b.2⟩)).1
  refine ⟨f,?_,?_,by simp [f]⟩
  · intro b d l
    apply Subtype.ext
    unfold f at l
    split at l <;> split at l
    · exact ‹b.val = a›.trans ‹d.val = a›.symm
    · exact ((avoid d ‹_›).1 l.symm).elim
    · exact ((avoid b ‹_›).1 l).elim
    exact inj (mem_erase.mpr ⟨‹_›,b.2⟩) (mem_erase.mpr ⟨‹_›,d.2⟩) l
  intro b
  unfold f
  split
  next l => rw [l]; exact ⟨j,aU⟩
  next n => exact ⟨(avoid b n).2,(h _ (mem_erase.mpr ⟨n,b.2⟩)).2⟩

theorem mergePieces {I : Type} (D : Finset I) (P : I → Finset V) (L : I → Edges V)
    (pm : ∀ i, PM G (P i) (L i)) (dis : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    PM G (D.biUnion P) (D.biUnion L) := by
  induction D using Finset.induction_on with
  | empty => simp [PM,blank,verts]
  | @insert i D n ih =>
    rw [biUnion_insert,biUnion_insert]
    refine ⟨(pm i).1.merge ih.1 ?_,by rw [joinVerts,(pm i).2,ih.2]⟩
    rw [(pm i).2,ih.2]
    apply disjoint_left.mpr
    intro x a h
    obtain ⟨j,b,c⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (dis i j (fun q => n (q ▸ b))) a c

theorem fullImage {I J : Type} [Fintype I] [DecidableEq J] {D : Finset J} {f : I → J} (inj : Function.Injective f)
    (s : ∀ i, f i ∈ D) (k : D.card = Fintype.card I) : univ.image f = D :=
  eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ _ => s _))
    (by rw [card_image_of_injective _ inj,card_univ,k])

theorem realizeContacts (r : R ⊆ X) (c : C = blocks G (X \ R)) (k : C.card = R.card)
    (fc : ∀ U ∈ C, FC G U) (g : R → Finset V) (inj : Function.Injective g)
    (d : ∀ i, g i ∈ C ∧ Contact G i.val (g i)) (M : Edges V) (m : Match G M) :
    ∃ F, PM G X F ∧ ∀ i : R, Contact M i.val (g i) → Contact F i.val (g i) ∧
      ∃ y ∈ g i, adj M i.val y ∧ adj F i.val y := by
  let P (i : R) := insert i.val (g i)
  have col (i) := memBlocks.mp (show g i ∈ blocks G (X \ R) by rw [← c]; exact (d i).1)
  have one (i : R) : ∃ L, PM G (P i) L ∧ (Contact M i.val (g i) →
      Contact L i.val (g i) ∧ ∃ y ∈ g i, adj M i.val y ∧ adj L i.val y) := by
    have a : ∃ y ∈ g i, adj G i.val y ∧ (Contact M i.val (g i) → adj M i.val y) := by
      by_cases h : Contact M i.val (g i)
      · obtain ⟨y,j,t⟩ := h
        exact ⟨_,j,⟨t.1,m.sub t.2⟩,fun _ => t⟩
      obtain ⟨y,j,t⟩ := (d i).2
      exact ⟨_,j,t,fun b => (h b).elim⟩
    obtain ⟨y,j,t,b⟩ := a
    obtain ⟨A,u⟩ := (fc _ (d i).1).2 _ j
    have n : i.val ∉ g i := fun l => (mem_sdiff.mp ((col i).1.1 l)).2 i.2
    have z : P i \ {i.val,y} = (g i).erase y := by ext; simp [P]; grind
    rw [← z] at u
    have pm := pmInsert t (mem_insert_self _ _) (mem_insert_of_mem j) u
    have l : adj (insert {i.val,y} A) i.val y := ⟨t.1,mem_insert_self _ _⟩
    exact ⟨_,pm,fun h => ⟨⟨_,j,l⟩,_,j,b h,l⟩⟩
  choose L pm uses using one
  have dis (i j) (n : i ≠ j) : Disjoint (P i) (P j) := by
    apply disjoint_left.mpr
    intro y h l
    rcases mem_insert.mp h with a|a <;> rcases mem_insert.mp l with b|b
    · exact n (Subtype.ext (a.symm.trans b))
    · exact (mem_sdiff.mp ((col j).1.1 b)).2 (a.symm ▸ i.2)
    · exact (mem_sdiff.mp ((col i).1.1 a)).2 (b.symm ▸ j.2)
    exact n (inj (blockEqual (col i) (col j) a b))
  have total : univ.biUnion P = X := by
    have eq := fullImage inj (fun i => (d i).1) (k.trans (Fintype.card_coe R).symm)
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,h⟩
      exact (mem_insert.mp h).elim (fun e => e.symm ▸ r i.2)
        (fun h => (mem_sdiff.mp ((col i).1.1 h)).1)
    intro h
    by_cases a : x ∈ R
    · exact ⟨⟨x,a⟩,mem_univ _,mem_insert_self _ _⟩
    obtain ⟨U,j,l⟩ := blockExists G (mem_sdiff.mpr ⟨h,a⟩)
    rw [← c,← eq] at j
    obtain ⟨i,q,rfl⟩ := mem_image.mp j
    exact ⟨_,q,mem_insert_of_mem l⟩
  have z := mergePieces univ P L pm dis
  rw [total] at z
  refine ⟨_,z,fun i h => ?_⟩
  obtain ⟨_,y,j,t,b⟩ := uses i h
  have l : adj (univ.biUnion L) i.val y := ⟨b.1,mem_biUnion.mpr ⟨_,mem_univ i,b.2⟩⟩
  exact ⟨⟨_,j,l⟩,_,j,t,l⟩

end General
