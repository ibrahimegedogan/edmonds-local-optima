module
public import GlobalDecision

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def ThreeConnected (G : Edges V) (X : Finset V) :=
  4 ≤ X.card ∧ ∀ T ⊆ X, T.card ≤ 2 → Connected G (X \ T)

def Brick (G : Edges V) (X : Finset V) :=
  Simple G ∧ verts G ⊆ X ∧ HasPM G X ∧ ThreeConnected G X ∧ Bicritical G X

def Rail := ℕ × Bool
def posV (i : ℕ) : Rail := (i,true)
def negV (i : ℕ) : Rail := (i,false)

theorem posInj : Function.Injective posV := fun _ _ e => congrArg Prod.fst e
theorem negInj : Function.Injective negV := fun _ _ e => congrArg Prod.fst e

@[simp]
theorem posEq (i j : ℕ) : posV i = posV j ↔ i = j := posInj.eq_iff
@[simp]
theorem negEq (i j : ℕ) : negV i = negV j ↔ i = j := negInj.eq_iff
@[simp]
theorem posNeg (i j : ℕ) : posV i ≠ negV j := fun e => Bool.noConfusion (congrArg Prod.snd e)
@[simp]
theorem negPos (i j : ℕ) : negV i ≠ posV j := (posNeg _ _).symm

def bands (n : ℕ) := (range n).image negV ∪ (range (n+2)).image posV
def stripX (k : ℕ) := bands (k+4)
def location (k : ℕ) (x : Rail) := min (k+1) (x.1 - (if x.2 then 2 else 1))
def twiceY (k : ℕ) (x : Rail) : ℤ :=
  if x.2 then if 2 ≤ x.1 ∧ x.1 ≤ k+3 then 3 else 1 else -1
def stripLink (k : ℕ) (x y : Rail) :=
  2 * (location k x : ℤ) ≤ 2 * location k y + twiceY k x + twiceY k y ∧
  2 * (location k y : ℤ) ≤ 2 * location k x + twiceY k x + twiceY k y
def permitted (k : ℕ) (e : Finset Rail) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, x ≠ y → stripLink k x y
def strip (k : ℕ) := (clique (stripX k)).filter (permitted k)

variable {i j r s : ℕ} {u v w : Rail}

theorem bandCases (a : u ∈ bands n) :
    (∃ i < n, negV i = u) ∨ ∃ i < n+2, posV i = u := by simpa [bands] using a

@[simp]
theorem negBand : negV i ∈ bands n ↔ i < n := by simp [bands]
@[simp]
theorem posBand : posV i ∈ bands n ↔ i < n+2 := by simp [bands]

theorem bandCard (n : ℕ) : (bands n).card = 2*n+2 := by
  have d : Disjoint ((range n).image negV) ((range (n+2)).image posV) := by
    apply disjoint_left.mpr
    simp only [mem_image]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,h⟩
    exact posNeg j i h
  rw [bands,card_union_of_disjoint d,card_image_of_injective _ posInj,
    card_image_of_injective _ negInj,card_range,card_range]
  omega

theorem stripOrder (k) : (stripX k).card = 2*k+10 := by rw [stripX,bandCard]; omega
theorem stripSimple (k) : Simple (strip k) :=
  fun _ i => (mem_powersetCard.mp (mem_filter.mp i).1).2
theorem stripSupport (k) : verts (strip k) ⊆ stripX k := by
  intro _ i
  obtain ⟨_,t,p⟩ := memV.mp i
  exact (mem_powersetCard.mp (mem_filter.mp t).1).1 p

theorem stripAdj (a : u ∈ stripX k) (b : v ∈ stripX k) (d : u ≠ v)
    (l : stripLink k u v) : adj (strip k) u v := by
  refine ⟨d,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,a,b],card_pair d⟩,?_⟩⟩
  intro x i y j n
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> first | contradiction | exact l | exact ⟨by unfold stripLink at l; omega,by unfold stripLink at l; omega⟩

theorem bandNP (a : i < k+4) (b : i ≤ j) (c : j ≤ i+2) :
    adj (strip k) (negV i) (posV j) := by
  apply stripAdj (negBand.mpr a) (posBand.mpr (by omega)) (negPos _ _)
  simp [stripLink,location,twiceY,posV,negV]
  split_ifs <;> omega

theorem bandPP (a : i < k+6) (b : j < k+6) (c : i ≤ j+3) (d : j ≤ i+3)
    (l : i ≠ j) : adj (strip k) (posV i) (posV j) := by
  apply stripAdj (posBand.mpr a) (posBand.mpr b) (fun e => l (posInj e))
  simp [stripLink,location,twiceY,posV]
  split_ifs <;> omega

theorem bandNeighbors (a : i < k+4) (b : i ≤ j) (c : j ≤ i+2)
    (e : adj (strip k) (negV i) v) (d : posV j ≠ v) : adj (strip k) (posV j) v := by
  have l := (mem_filter.mp e.2).2 _ (mem_insert_self _ _) _ (by simp : v ∈ ({negV i,v} : Finset Rail)) e.1
  have t := (mem_powersetCard.mp (mem_filter.mp e.2).1).1 (by simp : v ∈ ({negV i,v} : Finset Rail))
  rcases bandCases t with ⟨r,_,rfl⟩|⟨r,h,rfl⟩
  · simp [stripLink,location,twiceY,negV] at l
    omega
  apply bandPP (by omega) h _ _ (fun z => d (by rw [z]))
  all_goals
    simp [stripLink,location,twiceY,posV,negV] at l
    split_ifs at l <;> omega

end C3
