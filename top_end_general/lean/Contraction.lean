module
public import FractionalSupport

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {w t : Finset V → ℚ}

def project (S : Finset V) (x : V) (e : Finset V) :=
  if e ⊆ S then e else insert x (e ∩ S)

def touching (G : Edges V) (S : Finset V) := G.filter fun e => ¬ Disjoint e S

def contract (G : Edges V) (S : Finset V) (x : V) := (touching G S).image (project S x)

def pushMass (G : Edges V) (S : Finset V) (x : V) (t : Finset V → ℚ) (f : Finset V) :=
  ∑ e ∈ touching G S, if project S x e = f then t e else 0

theorem projectValue (G : Edges V) (S : Finset V) (x : V) (t w : Finset V → ℚ) :
    valLP (contract G S x) w (pushMass G S x t) =
      ∑ e ∈ touching G S, t e * w (project S x e) := by
  unfold valLP pushMass
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e i
  rw [sum_eq_single_of_mem (project S x e) (show project S x e ∈ contract G S x from mem_image_of_mem _ i)]
  · simp
  intro f _ d
  rw [ite_eq_right d.symm,zero_mul]

theorem projSub (S : Finset V) (x : V) (e : Finset V) : project S x e ⊆ insert x S := by
  unfold project
  split
  next h => exact h.trans (subset_insert _ _)
  exact insert_subset_insert _ inter_subset_right

theorem incidentCross (g : Simple G) (i : e ∈ touching G S) :
    e ⊆ S ∨ crosses S e := by
  obtain ⟨j,d⟩ := mem_filter.mp i
  obtain ⟨_,a,b⟩ := not_disjoint_iff.mp d
  exact crossOrInside (g _ j) a b

theorem contractSimple (g : Simple G) (i : x ∉ S) : Simple (contract G S x) := by
  intro f p
  obtain ⟨e,k,rfl⟩ := mem_image.mp p
  have b := g _ (mem_filter.mp k).1
  rcases incidentCross g k with s|s
  · rw [project,ite_eq_left s,b]
  rw [project,ite_eq_right (crossesOutside b s),
    card_insert_of_notMem (fun j => i (mem_inter.mp j).2)]
  exact congrArg (· + 1) (show (e ∩ S).card = 1 from s)

theorem contractAll (G : Edges V) (S : Finset V) (x : V) :
    verts (contract G S x) ⊆ insert x S := by
  intro a t
  obtain ⟨f,i,j⟩ := memV.mp t
  obtain ⟨e,_,rfl⟩ := mem_image.mp i
  exact projSub S x e j

theorem projectMass (i : x ∉ S) (p : U ⊆ S) (G : Edges V) (t : Finset V → ℚ) :
    mass (contract G S x) (pushMass G S x t) U = mass G t U := by
  rw [massSum,massSum]
  change valLP _ (fun f => mu f U) _ = _
  rw [projectValue,touching,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : Disjoint e S
  · have h : ¬crosses U e := by
      unfold crosses
      rw [disjoint_iff_inter_eq_empty.mp (a.mono_right p)]
      simp
    simp [a,mu,h]
  have eq : project S x e ∩ U = e ∩ U := by
    unfold project
    split
    · rfl
    ext z
    simp only [mem_inter,mem_insert]
    grind
  rw [ite_eq_left a]
  unfold mu crosses
  rw [eq]

theorem vertexCut (g : Simple G) (x : V) (t : Finset V → ℚ) :
    mass G t {x} = ∑ e ∈ G, if x ∈ e then t e else 0 := by
  rw [mass,boundary,sum_filter]
  exact sum_congr rfl fun e j => by
    rw [singletonCross (g _ j)]; by_cases h : x ∈ e <;> simp [h]

theorem contractFeasible (g : Simple G) (p : Fraction G X t)
    (s : S ⊆ X) (i : x ∉ S) (eq : mass G t S = 1) :
    Fractional (contract G S x) (insert x S) (oddFamily (insert x S) x) (pushMass G S x t) := by
  refine ⟨?_,?_,?_⟩
  · intro f _
    apply sum_nonneg
    intro e j
    split
    · exact p.1 _ (mem_filter.mp j).1
    exact le_rfl
  · intro y j
    rw [← vertexCut (contractSimple g i)]
    rcases mem_insert.mp j with rfl|u
    · have a := complementBoundary (contractSimple g i) (contractAll G S _) S
      rw [show insert y S \ S = {y} by ext; simp; grind] at a
      rw [mass,a]
      exact (projectMass i (Subset.refl S) _ _).trans eq
    rw [projectMass i (singleton_subset_iff.mpr u)]
    exact massSingle g p (s u)
  intro U j
  obtain ⟨q,o,k⟩ := oddMem.mp j
  have r : U ⊆ S := fun y u => (mem_insert.mp (q u)).resolve_left (fun h => o (h ▸ u))
  exact le_trans (p.2.2 U (r.trans s) k) (projectMass i r G t).ge

end General
