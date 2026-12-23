module
public import BicliqueGraph

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

theorem paddedSquare : HasAllOnesSquare A p ↔ rectangle A p := by
  constructor
  · rintro ⟨I,J,i,j,s,t,h⟩
    let pad (D : Finset ℕ) := insert a (insert (a+1) D)
    have size (D) (l : D ⊆ range a) : (pad D).card = D.card+2 := by
      have r : a ∉ D := fun m => (lt_irrefl a) (mem_range.mp (l m))
      have z : a+1 ∉ D := fun m => by have := mem_range.mp (l m); omega
      simp [pad,r,z,card_insert_of_notMem]
    have sub (D) (l : D ⊆ range a) : pad D ⊆ lows a := by
      simp only [pad,lows,dim,insert_subset_iff,mem_range]
      exact ⟨by omega,by omega,l.trans (range_mono (by omega))⟩
    refine ⟨pad I,pad J,sub _ i,sub _ j,by rw [size _ i,s],by rw [size _ j,t],?_⟩
    intro x r y q b c
    simp only [pad,mem_insert] at r q
    exact h x (by grind) y (by grind) b c
  rintro ⟨I,J,i,j,s,t,h⟩
  have cut (D) (l : D ⊆ lows a) (u : D.card = p+2) :
      ∃ E ⊆ D ∩ range a, E.card = p := by
    have h : D \ range a ⊆ {a,a+1} := by
      intro x v
      have z := mem_range.mp (l (mem_sdiff.mp v).1)
      have w := (mem_sdiff.mp v).2
      simp only [mem_range,mem_insert,mem_singleton] at w ⊢
      unfold dim at z
      omega
    have b := card_le_card h
    rw [card_pair (by omega)] at b
    have := card_sdiff_add_card_inter D (range a)
    exact exists_subset_card_eq (by omega)
  obtain ⟨K,l,b⟩ := cut _ i s
  obtain ⟨L,r,c⟩ := cut _ j t
  exact ⟨K,L,l.trans inter_subset_right,r.trans inter_subset_right,b,c,
    fun _ e _ f => h _ (mem_inter.mp (l e)).1 _ (mem_inter.mp (r f)).1⟩

def grid (I J : Finset ℕ) := I.image posV ∪ J.image negV

theorem gridDelete (I J : Finset ℕ) (i j) :
    grid I J \ {posV i,negV j} = grid (I.erase i) (J.erase j) := by
  ext x
  obtain ⟨s,b⟩ := x
  cases b
  · change negV s ∈ _ ↔ negV s ∈ _
    simp [grid,and_comm]
  change posV s ∈ _ ↔ posV s ∈ _
  simp [grid,and_comm]

theorem ordinaryFill (b : p ≤ a) (d : I ⊆ range (ord a)) (e : J ⊆ range (ord a))
    (eq : I.card = J.card) (enough : (I ∩ lows a).card + (J ∩ lows a).card ≤ I.card) :
    HasPM (brickReduction A p) (grid I J) := by
  induction I using Finset.strongInductionOn generalizing J with
  | _ I ih =>
    by_cases z : I.card = 0
    · rw [card_eq_zero.mp z,card_eq_zero.mp (eq.symm.trans z)]
      exact ⟨∅,blank _,by simp [grid,verts]⟩
    have pick (D : Finset ℕ) (n : 0 < D.card) : ∃ i ∈ D, i ∈ lows a ∨ (D ∩ lows a).card = 0 := by
      by_cases s : (D ∩ lows a).Nonempty
      · obtain ⟨i,h⟩ := s
        exact ⟨_,(mem_inter.mp h).1,.inl (mem_inter.mp h).2⟩
      obtain ⟨i,h⟩ := card_pos.mp n
      exact ⟨_,h,.inr (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp s))⟩
    obtain ⟨i,l,q⟩ := pick I (by omega)
    have choice : ∃ j ∈ J, (i ∉ lows a ∨ j ∉ lows a) ∧
        ((I.erase i) ∩ lows a).card + ((J.erase j) ∩ lows a).card ≤ (I.erase i).card := by
      have u (D : Finset ℕ) (i) : D.erase i ∩ lows a = (D ∩ lows a).erase i := by
        ext; simp
      by_cases x : i ∈ lows a
      · have r := card_pos.mpr (show (I ∩ lows a).Nonempty from ⟨i,mem_inter.mpr ⟨l,x⟩⟩)
        have t := card_sdiff_add_card_inter J (lows a)
        obtain ⟨j,k⟩ := card_pos.mp (by omega : 0 < (J \ lows a).card)
        obtain ⟨y,v⟩ := mem_sdiff.mp k
        refine ⟨_,y,.inr v,?_⟩
        rw [u,u,card_erase_of_mem (mem_inter.mpr ⟨l,x⟩),card_erase_of_mem l,
          erase_eq_of_notMem (by simp [v])]
        omega
      have zero := q.resolve_left x
      obtain ⟨j,y,v⟩ := pick J (by omega)
      refine ⟨_,y,.inl x,?_⟩
      rw [u,u,card_erase_of_mem l,erase_eq_of_notMem (by simp [x])]
      rcases v with v|v
      · rw [card_erase_of_mem (mem_inter.mpr ⟨y,v⟩)]; omega
      have := card_le_card (erase_subset j (J ∩ lows a))
      omega
    obtain ⟨j,r,h,k⟩ := choice
    have g : adj (brickReduction A p) (posV i) (negV j) := by
      rcases h with t|t
      · exact highRow b (mem_sdiff.mpr ⟨d l,t⟩) (mem_range.mp (e r))
      exact highCol b (mem_range.mp (d l)) (mem_sdiff.mpr ⟨e r,t⟩)
    obtain ⟨M,m⟩ := ih _ (erase_ssubset l) ((erase_subset _ _).trans d)
      ((erase_subset _ _).trans e) (by rw [card_erase_of_mem l,card_erase_of_mem r,eq]) k
    exact ⟨_,pmInsert (M := M) g (by simp [grid,l]) (by simp [grid,r]) (by rwa [gridDelete])⟩

theorem chooseSurvivor (b : 1 ≤ p) {T : Finset V} (small : T.card ≤ 2)
    (f : ℕ → V) (inj : Function.Injective f) (a : ℕ) :
    ∃ i ∈ chosen a p, f i ∉ T := by
  by_contra! no
  have h := card_le_card (image_subset_iff.mpr no)
  rw [card_image_of_injective _ inj,chosenSize] at h
  omega

theorem redThree (l : 1 ≤ p) (b : p ≤ a) :
    ThreeConnected (brickReduction A p) (redX a) := by
  refine ⟨by rw [redOrder]; unfold redN ord; omega,?_⟩
  intro T _ d
  obtain ⟨i,r,u⟩ := chooseSurvivor l d posV posInj a
  obtain ⟨j,s,v⟩ := chooseSurvivor l d negV negInj a
  have hi := (highRange (chosenHigh b r)).2.le
  have hj := (highRange (chosenHigh b s)).2.le
  have ri := mem_sdiff.mpr ⟨rowMem.mpr hi,u⟩
  have cj := mem_sdiff.mpr ⟨colMem.mpr hj,v⟩
  refine ⟨⟨_,ri⟩,?_⟩
  intro S h ne
  obtain ⟨x,t⟩ := ne
  have both : posV i ∈ S ∧ negV j ∈ S := by
    rcases redCases (mem_sdiff.mp (h.1 t)).1 with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · have w := h.2 _ t _ cj (allRows b k s)
      exact ⟨h.2 _ w _ ri (adjSym (allCols b r hj)),w⟩
    have w := h.2 _ t _ ri (adjSym (allCols b r k))
    exact ⟨w,h.2 _ w _ cj (allRows b hi s)⟩
  apply Subset.antisymm h.1
  intro y t
  rcases redCases (mem_sdiff.mp t).1 with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
  · exact h.2 _ both.2 _ t (adjSym (allRows b k s))
  exact h.2 _ both.1 _ t (allCols b r k)

end C3
