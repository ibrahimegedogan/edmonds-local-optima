module
public import FiniteChecks

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def cycleRank (n i : ℕ) := if i < n then 2*i else if i = n then 2*n-1 else 2*(i-n)-1

def eightG : Edges ℕ := {{0,8},{0,9},{0,10},{1,8},{1,9},{1,10},{2,8},{2,9},{2,10},{2,11},{2,12},{2,13},{3,8},{3,9},{3,10},{3,11},{3,12},{3,13},{4,8},{4,9},{4,10},{4,11},{4,12},{4,13},{5,8},{5,9},{5,10},{5,11},{5,12},{5,13},{5,14},{5,15},{6,8},{6,9},{6,10},{6,11},{6,12},{6,13},{6,14},{6,15},{7,8},{7,9},{7,10},{7,11},{7,12},{7,13},{7,14},{7,15},{0,1}}
def eightW : Edges ℕ := {{0,1},{2,8},{3,9},{4,10},{5,11},{6,12},{7,13}}
def eightA : Edges ℕ := {{0,8},{1,9},{2,10},{3,11},{4,12},{5,13},{6,14},{7,15}}
def eightB : Edges ℕ := {{0,9},{1,10},{2,11},{3,12},{4,13},{5,14},{6,15},{7,8}}
def eightBest : Edges ℕ := {{0,8},{1,9},{2,11},{3,12},{4,10},{5,14},{6,15},{7,13}}
def eightPrice (i : ℕ) := ([4,4,5,5,5,6,6,6,2,2,2,1,1,1,0,0] : List ℕ)[i]?.getD 3

theorem eightElementary : Elementary eightG (range 16) :=
  checkedElementary (A := eightA) (B := eightB) (cycleRank 8) (by decide)
    (by decide) (by decide) (by decide)

theorem eightRows : rows eightG (range 16) 0 = range 8 :=
  independentRows eightElementary (by decide) (by decide) (by decide) (by decide)

theorem eightSharp : Simple eightG ∧ verts eightG ⊆ range 16 ∧
    PM eightG (range 16 \ {14,15}) eightW ∧
    (rows eightG (range 16) 0).card = 8 ∧ Score eightG (range 16) eightW 2 ∧
    Witness eightG eightW 2 ∧ best eightG (nu eightG) eightW = 2 := by
  have s : Score eightG (range 16) eightW 2 := readPrice eightPrice (by decide) (by decide)
  have p : PM eightG (range 16) eightBest := readPerfect (by decide)
  have v : verts eightG ⊆ range 16 := by rw [nodesEq]; decide
  exact ⟨by unfold Simple; decide,v,readPerfect (by decide),by rw [eightRows,card_range],s,
    scoreWitness v p (readM (by decide)) (by decide) s,attained v p (by decide) s⟩

def fiveG : Edges ℕ := {{0,5},{0,6},{1,5},{1,6},{1,7},{1,8},{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{3,9},{4,5},{4,6},{4,7},{4,8},{4,9}}
def fiveW : Edges ℕ := {{1,5},{2,6},{3,7},{4,8}}
def fiveA : Edges ℕ := {{0,5},{1,6},{2,7},{3,8},{4,9}}
def fiveB : Edges ℕ := {{0,6},{1,7},{2,8},{3,9},{4,5}}
def fiveBest : Edges ℕ := {{0,5},{1,7},{2,6},{3,9},{4,8}}
def fivePrice (i : ℕ) := ([4,5,5,6,6,2,2,1,1,0] : List ℕ)[i]?.getD 3

theorem fiveElementary : Elementary fiveG (range 10) :=
  checkedElementary (A := fiveA) (B := fiveB) (cycleRank 5) (by decide)
    (by decide) (by decide) (by decide)

theorem fiveRows : rows fiveG (range 10) 0 = range 5 :=
  independentRows fiveElementary (by decide) (by decide) (by decide) (by decide)

theorem fiveSharp : Simple fiveG ∧ verts fiveG ⊆ range 10 ∧
    PM fiveG (range 10 \ {0,9}) fiveW ∧
    (rows fiveG (range 10) 0).card = 5 ∧ Score fiveG (range 10) fiveW 2 ∧
    Witness fiveG fiveW 2 ∧ best fiveG (nu fiveG) fiveW = 2 := by
  have s : Score fiveG (range 10) fiveW 2 := readPrice fivePrice (by decide) (by decide)
  have p : PM fiveG (range 10) fiveBest := readPerfect (by decide)
  have v : verts fiveG ⊆ range 10 := by rw [nodesEq]; decide
  exact ⟨by unfold Simple; decide,v,readPerfect (by decide),by rw [fiveRows,card_range],s,
    scoreWitness v p (readM (by decide)) (by decide) s,attained v p (by decide) s⟩

end C3
