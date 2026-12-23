module
public import LevelExamples

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem pairExterior (v : verts G ⊆ X) (has : HasPM G X) (eq : X = S ∪ T)
    (d : Disjoint S T) (q : T = {x,y}) (a : adj G x y)
    (i : z ∈ S) (b : adj G z x) (c : adj G z y) :
    Exterior G X S T ∧ T ∈ blocks G T := by
  have pair : HasPM G T := by
    rw [q]
    exact ⟨_,pmInsert a (by simp) (by simp) ⟨blank _,by simp [verts]⟩⟩
  have r : Accessible G S T := by
    rw [q]
    intro t j
    rcases mem_insert.mp j with h|h
    · subst t
      exact ⟨y,by simp,z,i,c,a.1,_,blank _,by simp [verts]⟩
    rw [mem_singleton.mp h]
    exact ⟨x,by simp,z,i,b,a.1.symm,_,blank _,by rw [pair_comm y x]; simp [verts]⟩
  refine ⟨⟨fun u j => mem_sdiff.mpr ⟨eq.symm ▸ mem_union_right S j,
    disjoint_right.mp d j⟩,pair,r,?_⟩,memBlocks.mpr ⟨⟨Subset.refl _,fun _ _ _ k _ => k⟩,?_⟩⟩
  · intro M m
    obtain ⟨F,f⟩ := has
    rw [← eq,allInside ((vmono m.sub).trans v),show M \ M = ∅ by ext; simp,card_empty,← f.2,
      f.1.count,← (maxOn v f).1]
    omega
  rw [q]
  apply rankedConnected (fun t => if t = x then 0 else 1) (mem_insert_self _ _)
  intro t j h
  rw [mem_singleton.mp ((mem_insert.mp j).resolve_left h)]
  exact ⟨x,by simp,by simp [a.1.symm],adjSym a⟩

theorem confirmPair [dec : DecidableEq V] (d : x ≠ y) (i : ({x,y} : Finset V) ∈ G) :
    adj G x y := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  exact ⟨d,i⟩

theorem confirmPorts [dec : DecidableEq V] (s : U ⊆ S)
    (check : ∀ x ∈ S, (∃ y ∈ T, x ≠ y ∧ ({x,y} : Finset V) ∈ G) ↔ x ∈ U) :
    portSet G S T = U := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  ext x
  exact ⟨fun h => (check x (mem_filter.mp h).1).mp (mem_filter.mp h).2,
    fun i => mem_filter.mpr ⟨s i,(check x (s i)).mpr i⟩⟩

theorem noExit [dec : DecidableEq V] (p : Elementary G S) (v : verts G ⊆ X) (has : HasPM G X)
    (s : S ⊆ X) (t : HasPM G (X \ S)) (low : Score G X W 0)
    (test : ∀ e ∈ G, ∀ a ∈ e, ∀ b ∈ e, a ∈ S → b ∉ S → e ∈ W) :
    S ∈ blocks (Hgraph G X) X ∧ ∀ e ∈ W, ¬Allowed G e := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  obtain ⟨F,f⟩ := has
  have no : ∀ e ∈ W, ¬Allowed G e := by
    rintro e a ⟨N,n,k⟩
    have z := low N (((maxOn v f).2 N).mp n)
    have := card_pos.mpr (show (N ∩ W).Nonempty from ⟨_,mem_inter.mpr ⟨k,a⟩⟩)
    omega
  refine ⟨memBlocks.mpr ⟨⟨s,?_⟩,(liftAllowed p s (Subset.refl _) t).2⟩,no⟩
  intro a i b _ h
  by_contra bad
  have al := (mem_filter.mp h.2).2
  rw [allInside v] at al
  exact no _ (test _ (mem_filter.mp (mem_filter.mp h.2).1).1 _ (by simp) _ (by simp) i bad) al

def pairQ : Finset ℕ := {16,17}
def eightLinks : Edges ℕ := (range 8).biUnion fun i => ({{i,16},{i,17}} : Edges ℕ)
def pocketG : Edges ℕ := insert pairQ (eightG.erase {0,1} ∪ eightLinks)
def pocketW : Edges ℕ := {{0,16},{1,17},{2,8},{3,9},{4,10},{5,11},{6,12},{7,13}}
def pocketBest := insert pairQ eightBest
def linkPrice (i : ℕ) := if i < 8 then 4 else if i < 16 then 2 else 3

theorem pocketPerfect : PM pocketG (range 18) pocketBest := readPerfect (by decide)

theorem eightPocket : Simple pocketG ∧ verts pocketG ⊆ range 18 ∧
    Elementary pocketG (range 16) ∧ range 16 ∈ blocks (Hgraph pocketG (range 18)) (range 18) ∧
    Exterior pocketG (range 18) (range 16) pairQ ∧ pairQ ∈ blocks pocketG pairQ ∧
    portSet pocketG (range 16) pairQ = range 8 ∧ (∀ e ∈ eightLinks, ¬ Allowed pocketG e) ∧
    Witness pocketG pocketW 2 ∧ best pocketG (nu pocketG) pocketW = 2 := by
  have v : verts pocketG ⊆ range 18 := by rw [nodesEq]; decide
  have has : HasPM pocketG (range 18) := ⟨_,pocketPerfect⟩
  have p : Elementary pocketG (range 16) :=
    checkedElementary (A := eightA) (B := eightB) (cycleRank 8) (by decide)
      (by decide) (by decide) (by decide)
  have t : HasPM pocketG (range 18 \ range 16) :=
    ⟨{pairQ},readPerfect (by decide)⟩
  have low : Score pocketG (range 18) eightLinks 0 := readPrice linkPrice (by decide) (by decide)
  obtain ⟨c,no⟩ := noExit p v has (by decide) t low (by decide)
  obtain ⟨ext,block⟩ := pairExterior (x := 16) (y := 17) (z := 0) (S := range 16) (T := pairQ)
    v has (by ext i; simp [pairQ]; omega) (by decide) (by ext; simp [pairQ])
    (confirmPair (by decide) (by decide)) (by decide) (confirmPair (by decide) (by decide))
    (confirmPair (by decide) (by decide))
  have price : Score pocketG (range 18) pocketW 2 := readPrice eightPrice (by decide) (by decide)
  exact ⟨by unfold Simple; decide,v,p,c,ext,block,confirmPorts (by decide) (by decide),no,
    scoreWitness v pocketPerfect (readM (by decide)) (by decide) price,
    attained v pocketPerfect (by decide) price⟩

end C3
