module
public import ReductionBrick

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

def rowSide (a) := (range (redN a)).image posV
def colSide (a) := (range (redN a)).image negV

theorem sideBalance {Z : Finset Rail} (_s : Z ⊆ redX a)
    (m : PM (brickReduction A p) (redX a \ Z) W) :
    2 * (inside W (rowSide a)).card + (Z ∩ rowSide a).card =
    2 * (inside W (colSide a)).card + (Z ∩ colSide a).card := by
  have eq : redX a \ rowSide a = colSide a := by
    ext x
    obtain ⟨t,b⟩ := x
    cases b
    · change negV t ∈ _ ↔ negV t ∈ _
      simp [rowSide,colSide,redX]
    change posV t ∈ _ ↔ posV t ∈ _
    simp [rowSide,colSide,redX]
  have bc := complementBoundary m.1.two ((vmono m.1.sub).trans (redSupport _ _)) (rowSide a)
  rw [eq] at bc
  have calcSide (S : Finset Rail) (q : S ⊆ redX a) :
      S.card = 2*(inside W S).card + (boundary W S).card + (Z ∩ S).card := by
    have r := shoreCount m.1 S
    rw [m.2,show (redX a \ Z) ∩ S = S \ Z by ext; simp; grind] at r
    rw [← r,inter_comm Z,card_sdiff_add_card_inter]
  have r := calcSide (rowSide a) subset_union_left
  have c := calcSide (colSide a) subset_union_right
  rw [bc] at c
  have size : (rowSide a).card = (colSide a).card := by
    rw [rowSide,colSide,card_image_of_injective _ posInj,card_image_of_injective _ negInj]
  omega

theorem rowBonusUsed (m : Match (brickReduction A p) W) (z : 0 < (inside W (rowSide a)).card) :
    bonus a posV ∈ W := by
  obtain ⟨e,h⟩ := card_pos.mp z
  obtain ⟨i,t⟩ := mem_filter.mp h
  rcases (mem_filter.mp (m.sub i)).2 with rfl|rfl|⟨r,s,rfl,_⟩
  · exact i
  · have := t (mem_insert_self _ _)
    simp [rowSide] at this
  have := t (by simp : negV s ∈ ({posV r,negV s} : Finset Rail))
  simp [rowSide] at this

theorem colBonusUsed (m : Match (brickReduction A p) W) (z : 0 < (inside W (colSide a)).card) :
    bonus a negV ∈ W := by
  obtain ⟨e,h⟩ := card_pos.mp z
  obtain ⟨i,t⟩ := mem_filter.mp h
  rcases (mem_filter.mp (m.sub i)).2 with rfl|rfl|⟨r,s,rfl,_⟩
  · have := t (mem_insert_self _ _)
    simp [colSide] at this
  · exact i
  have := t (mem_insert_self _ _)
  simp [colSide] at this

theorem excludeSame (b : p ≤ a) (i1 : i ≤ ord a) (j1 : j ≤ ord a) (d : i ≠ j)
    (t : Resistant (brickReduction A p) (redX a) W) :
    ¬PM (brickReduction A p) (redX a \ {posV i,posV j}) W ∧
    ¬PM (brickReduction A p) (redX a \ {negV i,negV j}) W := by
  obtain ⟨r,s⟩ := bonusIndex a p
  have x := Nat.lt_succ_of_le i1
  have y := Nat.lt_succ_of_le j1
  constructor
  · intro m
    have h := sideBalance (by simp [insert_subset_iff,i1,j1]) m
    have n : posV i ≠ posV j := by simpa using d
    rw [inter_eq_left.mpr (by simp [insert_subset_iff,rowSide,redN,x,y]),card_pair n,
      show ({posV i,posV j} : Finset Rail) ∩ colSide a = ∅ by ext; simp [colSide],
      card_empty] at h
    exact noSecond (rowMem.mpr i1) (rowMem.mpr j1) m t n (colBonusUsed m.1 (by omega))
      (allRows b i1 r) (adjSym (allRows b j1 s))
  intro m
  have h := sideBalance (by simp [insert_subset_iff,i1,j1]) m
  have n : negV i ≠ negV j := by simpa using d
  rw [show ({negV i,negV j} : Finset Rail) ∩ rowSide a = ∅ by ext; simp [rowSide],
    card_empty,inter_eq_left.mpr (by simp [insert_subset_iff,colSide,redN,x,y]),card_pair n] at h
  exact noSecond (colMem.mpr i1) (colMem.mpr j1) m t n (rowBonusUsed m.1 (by omega))
    (adjSym (allCols b r i1)) (allCols b s j1)

theorem orientHoles (b : p ≤ a) (x : u ∈ redX a) (y : v ∈ redX a) (n : u ≠ v)
    (m : PM (brickReduction A p) (redX a \ {u,v}) W)
    (t : Resistant (brickReduction A p) (redX a) W) :
    ∃ i ≤ ord a, ∃ j ≤ ord a, PM (brickReduction A p) (redX a \ {posV i,negV j}) W := by
  rcases redCases x with ⟨i,h,rfl⟩|⟨i,h,rfl⟩ <;> rcases redCases y with ⟨j,k,rfl⟩|⟨j,k,rfl⟩
  · exact ((excludeSame b h k (by simpa using n) t).1 m).elim
  · exact ⟨_,h,_,k,m⟩
  · exact ⟨_,k,_,h,pmReverse m⟩
  exact ((excludeSame b h k (by simpa using n) t).2 m).elim

theorem excludeBonuses (b : p ≤ a) (i1 : i ≤ ord a) (j1 : j ≤ ord a)
    (m : PM (brickReduction A p) (redX a \ {posV i,negV j}) W)
    (t : Resistant (brickReduction A p) (redX a) W) :
    bonus a posV ∉ W ∧ bonus a negV ∉ W := by
  have h := sideBalance (by simp [insert_subset_iff,i1,j1]) m
  have eq : ({posV i,negV j} : Finset Rail) ∩ rowSide a = {posV i} := by
    ext x
    by_cases z : x = posV i
    · subst x; simp [rowSide,redN,Nat.lt_succ_iff,i1]
    by_cases l : x = negV j
    · subst x; simp [rowSide,redN,Nat.lt_succ_iff]
    simp [z,l]
  have eq' : ({posV i,negV j} : Finset Rail) ∩ colSide a = {negV j} := by
    ext x
    by_cases z : x = posV i
    · subst x; simp [colSide,redN,Nat.lt_succ_iff]
    by_cases l : x = negV j
    · subst x; simp [colSide,redN,Nat.lt_succ_iff,j1]
    simp [z,l]
  rw [eq,eq',card_singleton,card_singleton] at h
  obtain ⟨r,s⟩ := bonusIndex a p
  have d : bonus a negV ≠ bonus a posV := by
    intro z
    have l : negV (dim a) ∈ bonus a posV := z ▸ (show negV (dim a) ∈ bonus a negV from mem_insert_self _ _)
    simp [bonus] at l
  have large : 0 < (inside W (rowSide a)).card → False := by
    intro l
    exact patchThree (rowMem.mpr i1) (colMem.mpr j1) m t (posNeg _ _)
      (colBonusUsed m.1 (by omega)) (rowBonusUsed m.1 l) d (allRows b i1 r)
      (adjSym (allRows b (highRange (chosenHigh b r)).2.le s)) (allCols b s j1)
  have a1 : dim a < redN a := by unfold redN ord; omega
  have a2 : dim a+1 < redN a := by unfold redN ord; omega
  constructor
  · exact fun l => large (card_pos.mpr ⟨_,mem_filter.mpr ⟨l,by simp [bonus,insert_subset_iff,rowSide,a1,a2]⟩⟩)
  intro l
  have z : 0 < (inside W (colSide a)).card := card_pos.mpr
    ⟨_,mem_filter.mpr ⟨l,by simp [bonus,insert_subset_iff,colSide,a1,a2]⟩⟩
  exact large (by omega)

end C3
