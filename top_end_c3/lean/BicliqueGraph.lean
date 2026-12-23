module
public import ThreeChanges

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

def dim (a : ℕ) := a+2
def ord (a : ℕ) := 2*dim a+4
def redN (a : ℕ) := ord a+1
def lows (a : ℕ) := range (dim a)
def highs (a : ℕ) := range (ord a) \ lows a
def chosen (a p : ℕ) := range (dim a + (p+2)) \ lows a
def redX (a : ℕ) := (range (redN a)).image posV ∪ (range (redN a)).image negV

def entry (A : Fin a → Fin a → Bool) (i j : ℕ) :=
  ∀ (hi : i < a) (hj : j < a), A ⟨i,hi⟩ ⟨j,hj⟩ = true

def HasAllOnesSquare (A : Fin a → Fin a → Bool) (p : ℕ) :=
  ∃ I J : Finset ℕ, I ⊆ range a ∧ J ⊆ range a ∧ I.card = p ∧ J.card = p ∧
    ∀ i ∈ I, ∀ j ∈ J, entry A i j

def rectangle (A : Fin a → Fin a → Bool) (p : ℕ) :=
  ∃ I J : Finset ℕ, I ⊆ lows a ∧ J ⊆ lows a ∧ I.card = p+2 ∧ J.card = p+2 ∧
    ∀ i ∈ I, ∀ j ∈ J, entry A i j

def linkRC (A : Fin a → Fin a → Bool) (p i j : ℕ) :=
  (i < ord a ∧ j < ord a ∧ ¬(i < dim a ∧ j < dim a ∧ entry A i j)) ∨
  (i = ord a ∧ j ∈ chosen a p) ∨ (j = ord a ∧ i ∈ chosen a p)

def bonus (a : ℕ) (f : ℕ → Rail) : Finset Rail := {f (dim a), f (dim a+1)}
def redEdge (A : Fin a → Fin a → Bool) (p : ℕ) (e : Finset Rail) :=
  e = bonus a posV ∨ e = bonus a negV ∨ ∃ i j, e = {posV i,negV j} ∧ linkRC A p i j

def brickReduction (A : Fin a → Fin a → Bool) (p : ℕ) :=
  (clique (redX a)).filter (redEdge A p)

theorem redSimple (A : Fin a → Fin a → Bool) (p) : Simple (brickReduction A p) :=
  fun _ i => (mem_powersetCard.mp (mem_filter.mp i).1).2

theorem redSupport (A : Fin a → Fin a → Bool) (p) : verts (brickReduction A p) ⊆ redX a := by
  intro _ i
  obtain ⟨_,k,t⟩ := memV.mp i
  exact (mem_powersetCard.mp (mem_filter.mp k).1).1 t

theorem redCases (h : u ∈ redX a) :
    (∃ i ≤ ord a, posV i = u) ∨ (∃ i ≤ ord a, negV i = u) := by
  simpa [redX,redN,Nat.lt_succ_iff] using h

@[simp]
theorem rowMem : posV i ∈ redX a ↔ i ≤ ord a := by simp [redX,redN,Nat.lt_succ_iff]
@[simp]
theorem colMem : negV i ∈ redX a ↔ i ≤ ord a := by simp [redX,redN,Nat.lt_succ_iff]

theorem redOrder (a) : (redX a).card = 2 * redN a := by
  have d : Disjoint ((range (redN a)).image posV) ((range (redN a)).image negV) := by
    apply disjoint_left.mpr
    rintro x i j
    obtain ⟨_,_,rfl⟩ := mem_image.mp i
    simp at j
  rw [redX,card_union_of_disjoint d,card_image_of_injective _ negInj,
    card_image_of_injective _ posInj,card_range,two_mul]

theorem chosenHigh (b : p ≤ a) : chosen a p ⊆ highs a := by
  apply sdiff_subset_sdiff (range_mono _) (Subset.refl _)
  unfold ord dim
  omega

theorem chosenSize (a p) : (chosen a p).card = p+2 := by
  rw [chosen,lows,card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]
  omega

theorem highSize (a) : (highs a).card = dim a + 4 := by
  rw [highs,lows,card_sdiff_of_subset (range_mono (by unfold ord; omega)),card_range,card_range]
  unfold ord
  omega

theorem highRange (i : j ∈ highs a) : dim a ≤ j ∧ j < ord a := by
  simpa [highs,lows,and_comm] using i

theorem redCross (b : p ≤ a) (t : linkRC A p i j) :
    adj (brickReduction A p) (posV i) (negV j) := by
  have s : i ≤ ord a ∧ j ≤ ord a := by
    rcases t with h|h|h
    · omega
    · have := highRange (chosenHigh b h.2); omega
    have := highRange (chosenHigh b h.2); omega
  exact ⟨posNeg _ _,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff,s.1,s.2],card_pair (posNeg _ _)⟩,.inr (.inr ⟨_,_,rfl,t⟩)⟩⟩

theorem crossOnly (t : adj (brickReduction A p) (posV i) (negV j)) : linkRC A p i j := by
  rcases (mem_filter.mp t.2).2 with h|h|⟨r,s,h,k⟩
  · have l : negV j ∈ bonus a posV := h ▸ (by simp : negV j ∈ ({posV i,negV j} : Finset Rail))
    simp [bonus] at l
  · have l : posV i ∈ bonus a negV := h ▸ (mem_insert_self _ _ : posV i ∈ ({posV i,negV j} : Finset Rail))
    simp [bonus] at l
  have l : posV i ∈ ({posV r,negV s} : Finset Rail) := h ▸
    (mem_insert_self _ _ : posV i ∈ ({posV i,negV j} : Finset Rail))
  have u : negV j ∈ ({posV r,negV s} : Finset Rail) := h ▸
    (by simp : negV j ∈ ({posV i,negV j} : Finset Rail))
  simp at l u
  rwa [l,u]

theorem highRow (b : p ≤ a) (h : i ∈ highs a) (l : j < ord a) :
    adj (brickReduction A p) (posV i) (negV j) :=
  redCross b (.inl ⟨(highRange h).2,l,fun e => (highRange h).1.not_gt e.1⟩)

theorem highCol (b : p ≤ a) (l : i < ord a) (h : j ∈ highs a) :
    adj (brickReduction A p) (posV i) (negV j) :=
  redCross b (.inl ⟨l,(highRange h).2,fun e => (highRange h).1.not_gt e.2.1⟩)

theorem allRows (b : p ≤ a) (l : i ≤ ord a) (h : j ∈ chosen a p) :
    adj (brickReduction A p) (posV i) (negV j) := by
  rcases l.eq_or_lt with d|d
  · exact redCross b (.inr (.inl ⟨d,h⟩))
  exact highCol b d (chosenHigh b h)

theorem allCols (b : p ≤ a) (h : i ∈ chosen a p) (l : j ≤ ord a) :
    adj (brickReduction A p) (posV i) (negV j) := by
  rcases l.eq_or_lt with d|d
  · exact redCross b (.inr (.inr ⟨d,h⟩))
  exact highRow b (chosenHigh b h) d

end C3
