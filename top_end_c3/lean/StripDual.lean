module
public import StripMatchings

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {i j r s : ℕ} {u v w : Rail}

def gap (i : ℕ) := (range (i+2)).image negV ∪ (range (i+3)).image posV
def gaps (k : ℕ) := (range (k+1)).image gap
def stripPot (k : ℕ) (x : Rail) : ℚ := (twiceY k x : ℚ)/2

theorem gapCard (i) : (gap i).card = 2*i+5 := by
  have d : Disjoint ((range (i+2)).image negV) ((range (i+3)).image posV) := by
    apply disjoint_left.mpr
    rintro x a t
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    simp at t
  rw [gap,card_union_of_disjoint d,card_image_of_injective _ posInj,
    card_image_of_injective _ negInj,card_range,card_range]
  omega

theorem gapInj : Function.Injective gap := by
  intro i j h
  have t := congrArg Finset.card h
  rw [gapCard,gapCard] at t
  omega

theorem gapLocation (a : u ∈ stripX k) (b : i < k+1) :
    u ∈ gap i ↔ location k u ≤ i := by
  rcases bandCases a with ⟨s,_,rfl⟩|⟨s,_,rfl⟩
  · simp [gap]; simp [location,negV]
    omega
  simp [gap]; simp [location,posV]
  omega

theorem stripLoad (a : u ∈ stripX k) (b : v ∈ stripX k) (d : u ≠ v)
    (l : location k u ≤ location k v) :
    loadCut (gaps k) (fun _ => 1) {u,v} = (location k v : ℚ) - location k u := by
  have eq : ((range (k+1)).filter fun i => crosses (gap i) {u,v}) =
      range (location k v) \ range (location k u) := by
    have h : location k v ≤ k+1 := min_le_left _ _
    ext i
    simp only [mem_filter,mem_range,mem_sdiff,pairCross d]
    by_cases r : i < k+1
    · rw [gapLocation a r,gapLocation b r]
      omega
    omega
  rw [loadCut,gaps,sum_image gapInj.injOn,sum_boole,eq,
    card_sdiff_of_subset (range_mono l),card_range,card_range,Nat.cast_sub l]

theorem selectedWeight {e : Finset Rail} (i : e ∈ stripW k) :
    (∑ x ∈ e, stripPot k x) = 1 ∧ loadCut (gaps k) (fun _ => 1) e = 0 := by
  have sub : e ⊆ stripX k := fun _ j => (mem_sdiff.mp
    ((stripNear k).2.subset (memV.mpr ⟨_,i,j⟩))).1
  have step (u v) (n : u ≠ v) (l : location k u = location k v)
      (h : twiceY k u + twiceY k v = 2) (t : e = {u,v}) :
      (∑ x ∈ e, stripPot k x) = 1 ∧ loadCut (gaps k) (fun _ => 1) e = 0 := by
    subst e
    rw [stripLoad (sub (mem_insert_self _ _)) (sub (by simp)) n l.le,l,sub_self,
      sum_pair n,stripPot,stripPot]
    have eq : (twiceY k u : ℚ) + twiceY k v = 2 := by exact_mod_cast h
    exact ⟨by linarith,rfl⟩
  rcases mem_insert.mp i with r|r
  · exact step _ _ (by simp) (by simp [location,posV]) (by simp [twiceY,posV]) r
  rcases mem_insert.mp r with r|r
  · exact step _ _ (by simp) (by simp [location,posV]) (by simp [twiceY,posV]) r
  obtain ⟨j,a,t⟩ := mem_image.mp r
  have ne := (mem_erase.mp a).1
  have lt := mem_range.mp (mem_erase.mp a).2
  exact step _ _ (negPos _ _) (by simp [location,negV,posV])
    (by simp [twiceY,negV,posV]; split_ifs <;> omega) t.symm

theorem stripDual (k) :
    Dual (strip k) (stripX k) (gaps k) (pmVec (stripW k)) (stripPot k) (fun _ => 1) := by
  constructor
  · intro S t
    obtain ⟨i,a,rfl⟩ := mem_image.mp t
    have b := mem_range.mp a
    rw [gapCard]
    refine ⟨?_,by omega,by norm_num⟩
    intro x h
    rcases mem_union.mp h with l|l <;> obtain ⟨j,p,rfl⟩ := mem_image.mp l <;>
      have := mem_range.mp p
    · exact negBand.mpr (by omega)
    exact posBand.mpr (by omega)
  intro e i
  refine ⟨by unfold pmVec; split <;> norm_num,?_⟩
  unfold slack pmVec
  split
  next h => rw [(selectedWeight h).1,(selectedWeight h).2]; norm_num
  next =>
    obtain ⟨u,v,d,rfl⟩ := card_eq_two.mp (stripSimple k _ i)
    have s := (mem_powersetCard.mp (mem_filter.mp i).1).1
    have a := s (mem_insert_self _ _)
    have b := s (by simp : v ∈ ({u,v} : Finset Rail))
    obtain ⟨x,y⟩ := (mem_filter.mp i).2 _ (mem_insert_self _ _) _ (by simp) d
    have r : 2 * (location k u : ℚ) ≤ 2 * location k v + twiceY k u + twiceY k v :=
      by exact_mod_cast x
    have t : 2 * (location k v : ℚ) ≤ 2 * location k u + twiceY k u + twiceY k v :=
      by exact_mod_cast y
    rw [sum_pair d,stripPot,stripPot]
    rcases le_total (location k u) (location k v) with l|l
    · rw [stripLoad a b d l]; linarith
    rw [pair_comm u v,stripLoad b a (Ne.symm d) l]
    linarith

end C3
