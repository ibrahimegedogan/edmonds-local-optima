module
public import FiniteChecks

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

theorem nonadjacentHoles (p : PM G (X \ {x,y}) W) (i : x ∈ X) (j : y ∈ X)
    (no : ¬adj G x y) : Score G X W (W.card-1) := by
  intro M m
  by_contra bad
  have sub : W ⊆ M := (eq_of_subset_of_card_le (show M ∩ W ⊆ W from inter_subset_right)
    (by omega)).symm.subset.trans inter_subset_left
  obtain ⟨F,f⟩ := ((extendPM W).mp ⟨_,m,sub⟩).2.2
  have eq : verts F = {x,y} := by rw [f.2,p.2]; ext; simp; grind
  obtain ⟨z,a,b⟩ := matePair f.1 (x := x) (by simp [eq])
  have u := eq.subset (memV.mpr ⟨_,b,show z ∈ ({x,z} : Finset V) by simp⟩)
  exact no ((mem_singleton.mp ((mem_insert.mp u).resolve_left a.1.symm)) ▸ a)

theorem certifyDegree {L : Finset (Edges V)} [dec : DecidableEq V] (s : ∀ t ∈ S, x ≠ t ∧
    ∃ F ∈ L, PM G X F ∧ ({x,t} : Finset V) ∈ F) :
    S.card ≤ (nb (Hgraph G X) x).card := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  apply card_le_card
  intro t i
  obtain ⟨d,F,_,p,u⟩ := s t i
  exact memNb.mpr ⟨d,allowedInPM p u⟩

def minusPair : Edges ℕ := ((range 8).powersetCard 2).erase {0,1}
def sixW : Edges ℕ := {{2,3},{4,5},{6,7}}
def sixBest : Edges ℕ := {{0,2},{1,3},{4,5},{6,7}}
def sixPMs : Finset (Edges ℕ) := {sixBest,{{0,3},{1,2},{4,5},{6,7}},
  {{0,4},{1,5},{2,3},{6,7}},{{0,5},{1,4},{2,3},{6,7}},
  {{0,6},{1,7},{2,3},{4,5}},{{0,7},{1,6},{2,3},{4,5}}}

theorem checkSix (x : ℕ) (i : x ∈ ({2,3,4,5,6,7} : Finset ℕ)) :
    0 ≠ x ∧ ∃ F ∈ sixPMs, PM minusPair (range 8) F ∧ ({0,x} : Finset ℕ) ∈ F := by
  have c : ∀ t ∈ ({2,3,4,5,6,7} : Finset ℕ), 0 ≠ t ∧ ∃ F ∈ sixPMs,
      (checkM minusPair F = true ∧ nodes F = range 8) ∧ ({0,t} : Finset ℕ) ∈ F := by decide
  obtain ⟨a,F,j,p,e⟩ := c x i
  exact ⟨a,F,j,readPerfect p,e⟩

theorem noPair [dec : DecidableEq V] (n : ({x,y} : Finset V) ∉ G) : ¬adj G x y := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  exact fun a => n a.2

theorem degreeCheck [dec : DecidableEq V] (p : PM G (X \ {x,y}) W)
    (i : x ∈ X) (j : y ∈ X) (d : x ≠ y) (n : ¬adj G x y) (has : HasPM G X)
    (size : W.card = 3) : Score G X W 2 ∧ (nb (Hgraph G X) x).card ≤ 6 := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  have s := nonadjacentHoles p i j n
  rw [size] at s
  exact ⟨s,exposedDegree has p i j d s⟩

set_option maxHeartbeats 2000000 in
theorem sixSharp : Simple minusPair ∧ verts minusPair ⊆ range 8 ∧ Elementary minusPair (range 8) ∧
    PM minusPair (range 8 \ {0,1}) sixW ∧ (nb (Hgraph minusPair (range 8)) 0).card = 6 ∧
    Witness minusPair sixW 2 ∧ best minusPair (nu minusPair) sixW = 2 := by
  have w : PM minusPair (range 8 \ {0,1}) sixW := readPerfect (by decide)
  have p : PM minusPair (range 8) sixBest := readPerfect (by decide)
  have v : verts minusPair ⊆ range 8 := by rw [nodesEq]; decide
  obtain ⟨s,l⟩ := degreeCheck w (by decide) (by decide) (by decide) (noPair (by decide))
    ⟨_,p⟩ (by decide)
  have elem : Elementary minusPair (range 8) :=
    checkedElementary (A := sixBest) (B := {{0,7},{2,1},{3,4},{5,6}})
      (fun i => ([0,2,1,3,4,5,6,7] : List ℕ)[i]?.getD 0) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨by unfold Simple; decide,v,elem,w,
    le_antisymm l ((show 6 ≤ ({2,3,4,5,6,7} : Finset ℕ).card by decide).trans (certifyDegree checkSix)),
    scoreWitness v p w.1 (by decide) s,attained v p (by decide) s⟩

end C3
