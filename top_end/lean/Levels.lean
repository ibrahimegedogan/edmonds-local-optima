module
public import Defs

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopBip
variable {L R : Type} {G : Graph L R} {M F P : Edges L R} {x : L} {y : R} {i k n : ℕ}

def lev (G : Graph L R) (M : Edges L R) (k : ℕ) (x : L) :=
  Nat.find (show ∃ i, Reach G M i x ∨ k ≤ i from ⟨k,.inr le_rfl⟩)

def colLev (G : Graph L R) (M : Edges L R) (k : ℕ) (y : R) :=
  if h : ∃ x, (x,y) ∈ M then lev G M k h.choose - 1 else k

theorem cap (G : Graph L R) (M : Edges L R) (k : ℕ) (x : L) : lev G M k x ≤ k := by
  unfold lev
  exact Nat.find_min' _ (.inr le_rfl)

theorem atMost : lev G M k x ≤ i ↔ Reach G M i x ∨ k ≤ i := by
  unfold lev
  constructor
  · intro h
    have w := Nat.find_spec (show ∃ d, Reach G M d x ∨ k ≤ d from ⟨k,.inr le_rfl⟩)
    exact w.imp (fun e => e.mono h) (fun z => z.trans h)
  exact fun a => Nat.find_min' _ a

theorem freeRow (f : x ∉ rows M) : lev G M k x = 0 :=
  Nat.eq_zero_of_le_zero (atMost.mpr (.inl (.free f)))

theorem freeCol (f : y ∉ cols M) : colLev G M k y = k := by
  rw [colLev,dite_eq_right (mt mem_cols.mpr f)]

theorem matched (m : Valid G M) (e : (x,y) ∈ M) :
    colLev G M k y = lev G M k x - 1 := by
  have h : ∃ u, (u,y) ∈ M := ⟨x,e⟩
  rw [colLev,dite_eq_left h,m.right h.choose_spec e]

theorem rise (m : Valid G M) (pos : 0 < k) (e : (x,y) ∈ M) :
    lev G M k x = colLev G M k y + 1 := by
  rw [matched m e]
  have z : ¬ lev G M k x ≤ 0 := by
    intro l
    have g := (atMost.mp l).resolve_right (by omega)
    cases g with
    | free f => exact f (row e)
  omega

theorem downward (m : Local G M k) (e : G x y) : colLev G M k y ≤ lev G M k x := by
  by_cases t : lev G M k x < k
  · have a := (atMost.mp (le_refl (lev G M k x))).resolve_right (by omega)
    obtain ⟨u,l,r⟩ := m.cover a e t
    have b : lev G M k u ≤ lev G M k x + 1 := atMost.mpr (.inl r)
    rw [matched m.1 l]
    omega
  by_cases b : y ∈ cols M
  · obtain ⟨a,h⟩ := mem_cols.mp b
    rw [matched m.1 h]
    have := cap G M k a
    omega
  rw [freeCol b]
  omega

def cross (F : Edges L R) (l : L → ℕ) (b : R → ℕ) (i : ℕ) :=
  F.filter fun e => b e.2 ≤ i ∧ i < l e.1

theorem filtered (f : Valid G F) (l : L → ℕ) (b : R → ℕ)
    (down : ∀ x y, G x y → b y ≤ l x) (i : ℕ) :
    ((rows F).filter fun x => l x ≤ i).card + (cross F l b i).card =
    ((cols F).filter fun y => b y ≤ i).card := by
  let A := F.filter fun e => l e.1 ≤ i
  let B := F.filter fun e => b e.2 ≤ i
  have ra : rows A = (rows F).filter fun x => l x ≤ i := by
    ext x
    simp only [mem_rows,A,mem_filter]
    grind
  have cb : cols B = (cols F).filter fun y => b y ≤ i := by
    ext y
    simp only [mem_cols,B,mem_filter]
    grind
  have sub : A ⊆ B := by
    rintro ⟨x,y⟩ e
    obtain ⟨j,h⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨j,(down _ _ (f.edge j)).trans h⟩
  have eq : cross F l b i = B \ A := by
    ext e
    simp only [cross,B,A,mem_filter,mem_sdiff]
    grind
  rw [← ra,← cb,(f.sub (filter_subset _ _)).nr,(f.sub (filter_subset _ _)).nc,eq,
    card_sdiff_of_subset sub]
  change A.card + (B.card - A.card) = B.card
  have := card_le_card sub
  omega

variable [Fintype L] [Fintype R]

theorem accounting (f : Valid G F) (l : L → ℕ) (b : R → ℕ)
    (down : ∀ x y, G x y → b y ≤ l x) (i : ℕ) :
    (univ.filter fun x => l x ≤ i).card + (cross F l b i).card +
      ((freeR F).filter fun y => b y ≤ i).card +
      ((freeL F).filter fun x => i < l x).card =
    (univ.filter fun y => b y ≤ i).card + (freeL F).card := by
  have part {X : Type} [Fintype X] (S : Finset X) (p : X → Prop) [DecidablePred p] :
      (S.filter p).card + ((univ \ S).filter p).card = (univ.filter p).card := by
    rw [show (univ \ S).filter p = univ.filter p \ S.filter p from by ext; simp; tauto,
      card_sdiff_of_subset (filter_subset_filter p (subset_univ S))]
    have := card_le_card (filter_subset_filter p (subset_univ S))
    omega
  have h := filtered f l b down i
  have g := part (rows F) (fun x => l x ≤ i)
  have d := part (cols F) (fun y => b y ≤ i)
  have c := card_filter_add_card_filter_not (s := freeL F) (fun x => l x ≤ i)
  simp only [not_le,freeL,freeR] at c ⊢
  omega

theorem equation (m : Local G M k) (f : Valid G F) (s : F.card = M.card+1) (lt : i < k) :
    let l := lev G M k
    let b := colLev G M k
    (cross F l b i).card + ((freeR F).filter fun y => b y ≤ i).card +
      ((freeL F).filter fun x => i < l x).card + 1 =
    (M.filter fun e => l e.1 = i+1).card := by
  intro l b
  have d := fun x y (e : G x y) => downward m e
  have a := accounting m.1 l b d i
  have q := accounting f l b d i
  have eq : cross M l b i = M.filter fun e => l e.1 = i+1 := by
    ext ⟨x,y⟩
    simp only [cross,mem_filter,and_congr_right_iff]
    intro h
    have g : l x = b y+1 := rise m.1 (by omega) h
    omega
  have u : ((freeL M).filter fun x => i < l x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x z
    obtain ⟨v,w⟩ := mem_filter.mp z
    have : l x = 0 := freeRow (mem_sdiff.mp v).2
    omega
  have v : ((freeR M).filter fun y => b y ≤ i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y z
    obtain ⟨v,w⟩ := mem_filter.mp z
    have : b y = k := freeCol (mem_sdiff.mp v).2
    omega
  rw [eq,u,v,card_empty,card_empty] at a
  have := f.fr
  have := m.1.fr
  omega

end TopBip
