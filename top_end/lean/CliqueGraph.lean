module
public import BipartiteIS
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopIS
namespace Reduction
variable {V : Type} {H : Finset (Finset V)} {S : Finset V} {k : ℕ}

abbrev Left (V : Type) := (V ⊕ ℕ) ⊕ Finset V
abbrev Right (V : Type) := ℕ ⊕ Finset V
def co (k : ℕ) := k+k.choose 2
def pad (S : Finset V) (k : ℕ) := 2*co k+(k+1)+1-S.card
def v (S : Finset V) (k : ℕ) := S.card+pad S k
def a (S : Finset V) (H : Finset (Finset V)) (k : ℕ) := v S k+H.card
def left (S : Finset V) (H : Finset (Finset V)) (k : ℕ) : Finset (Left V) :=
  (S.disjSum (range (pad S k))).disjSum H
def right (S : Finset V) (H : Finset (Finset V)) (k : ℕ) : Finset (Right V) :=
  (range (v S k-(k+1))).disjSum H

def label (x : V) : Left V := .inl (.inl x)
def graph : Graph (Left V) (Right V)
  | _, .inl _ => True
  | .inl (.inl x), .inr e => x ∈ e
  | .inl (.inr _), .inr _ => False
  | .inr f,.inr e => f = e

def Clique (S : Finset V) (H : Finset (Finset V)) (k : ℕ) :=
  ∃ T ⊆ S, T.card = k ∧ powersetCard 2 T ⊆ H

theorem formula (k : ℕ) : co k = k+k*(k-1)/2 := by rw [co,Nat.choose_two_right]

theorem big (S : Finset V) (k : ℕ) : 2*co k+(k+1)+1 ≤ v S k := by unfold v pad; omega

theorem sizes (S : Finset V) (H : Finset (Finset V)) (k : ℕ) :
    (left S H k).card = a S H k ∧ (right S H k).card = a S H k-(k+1) := by
  have := big S k
  simp only [left,right,card_disjSum,card_range,a]
  constructor
  · rfl
  omega

variable {A : Finset (Left V)} {B : Finset (Right V)}

theorem privateOnly (i : Indep graph (left S H k) (right S H k) A B) (h : A.Nonempty) :
    B.card ≤ H.card ∧ B.card ≤ (left S H k \ A).card := by
  obtain ⟨x,t⟩ := h
  let C := H.filter fun e => (Sum.inr e : Left V) ∉ A
  have sub : B ⊆ C.image Sum.inr := by
    rintro (j|e) l
    · exact (i.clear x t _ l trivial).elim
    have a := inr_mem_disjSum.mp (i.right l)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨a,fun z => i.clear _ z _ l rfl⟩)
  have b := (card_le_card sub).trans card_image_le
  refine ⟨b.trans (card_le_card (filter_subset _ _)),b.trans ?_⟩
  apply card_le_card_of_injOn (Sum.inr : Finset V → Left V)
  · exact fun e l => mem_sdiff.mpr ⟨inr_mem_disjSum.mpr (mem_filter.mp l).1,(mem_filter.mp l).2⟩
  exact fun _ _ _ _ h => Sum.inr.inj h

theorem independence (S : Finset V) (H : Finset (Finset V)) (k : ℕ) :
    alpha graph (left S H k) (right S H k) = a S H k := by
  obtain ⟨A,B,h,e⟩ := maxPair graph (left S H k) (right S H k)
  have t := shore graph (left S H k) (right S H k)
  obtain ⟨l,r⟩ := sizes S H k
  by_cases p : A.Nonempty
  · have := (privateOnly h p).2
    have := card_sdiff_add_card_eq_card h.left
    omega
  have := card_le_card h.right
  rw [not_nonempty_iff_eq_empty.mp p,card_empty] at e
  omega

theorem sole (pos : 3 ≤ k)
    (h : Stable graph (left S H k) (right S H k) (a S H k-co k) A B)
    (l : A.card+B.card ≤ a S H k-(k+1)) : A = ∅ ∧ B = right S H k := by
  let _ : DecidableEq (Left V) := Classical.typeDecidableEq _
  let _ : DecidableEq (Right V) := Classical.typeDecidableEq _
  have sz := (sizes S H k).1
  have wide : 2*co k+(k+1)+1+H.card ≤ a S H k := Nat.add_le_add_right (big S k) _
  have t : Indep graph (left S H k) (right S H k) (left S H k) ∅ :=
    ⟨Subset.rfl,empty_subset _,by simp⟩
  have z : A.card < co k := by
    by_contra! bad
    have q := card_sdiff_add_card_eq_card h.1.left
    have z : (left S H k \ A).card + ((∅ : Finset (Right V)) \ B).card ≤ a S H k-co k := by simp; omega
    have := h.2 _ _ t z
    rw [card_empty] at this
    omega
  have e : A = ∅ := by
    by_contra n
    have := (privateOnly h.1 (ne_empty_iff_nonempty.mp n)).1
    obtain ⟨W,w,s⟩ := exists_subset_card_eq (show A.card+B.card+1 ≤ (left S H k).card by omega)
    have i : Indep graph (left S H k) (right S H k) W ∅ := ⟨w,empty_subset _,by simp⟩
    have b : (W \ A).card + ((∅ : Finset (Right V)) \ B).card ≤ a S H k-co k := by
      have := card_le_card (show W \ A ⊆ W from sdiff_subset)
      simp only [empty_sdiff,card_empty]
      omega
    have v := h.2 _ _ i b
    rw [card_empty] at v
    omega
  exact ⟨e,(isRest h (by omega)).trans (by simp [e,rest,nb])⟩

def lost (H : Finset (Finset V)) (Z : Finset (Left V)) :=
  H.filter fun e => Sum.inr e ∈ Z ∧ ∀ x ∈ e, label x ∈ Z

theorem lostCount (simple : H ⊆ powersetCard 2 S) (_sub : A ⊆ left S H k) (ne : A.Nonempty) :
    (nb graph (right S H k) A).card + (lost H (left S H k \ A)).card = (right S H k).card := by
  have eq : right S H k \ nb graph (right S H k) A =
      (lost H (left S H k \ A)).image Sum.inr := by
    ext y
    constructor
    · intro h
      obtain ⟨i,w⟩ := mem_sdiff.mp h
      have no (x) (l : x ∈ A) (p : graph x y) : False := w (mem_filter.mpr ⟨i,x,l,p⟩)
      cases y with
      | inl j => obtain ⟨x,l⟩ := ne; exact (no x l trivial).elim
      | inr e =>
        have m := inr_mem_disjSum.mp i
        refine mem_image_of_mem _ (mem_filter.mpr ⟨m,mem_sdiff.mpr ⟨inr_mem_disjSum.mpr m,
          fun t => no _ t rfl⟩,fun x t => mem_sdiff.mpr ⟨?_,fun z => no _ z t⟩⟩)
        exact inl_mem_disjSum.mpr (inl_mem_disjSum.mpr ((mem_powersetCard.mp (simple m)).1 t))
    intro h
    obtain ⟨e,l,rfl⟩ := mem_image.mp h
    obtain ⟨m,i,w⟩ := mem_filter.mp l
    refine mem_sdiff.mpr ⟨inr_mem_disjSum.mpr m,fun z => ?_⟩
    obtain ⟨_,(x|f),u,g⟩ := mem_filter.mp z
    · cases x with
      | inl x => exact (mem_sdiff.mp (w x g)).2 u
      | inr _ => exact g.elim
    change f = e at g
    exact (mem_sdiff.mp i).2 (g ▸ u)
  have t := card_sdiff_add_card_eq_card (nbSub graph (right S H k) A)
  rw [eq,card_image_of_injective _ Sum.inr_injective] at t
  omega

end Reduction
end TopIS
