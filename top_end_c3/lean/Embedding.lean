module
public import Radius

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {D : Type} {ι : V → D}

def rename (ι : V → D) (G : Edges V) : Edges D := G.image (image ι)

theorem edgeEmbedding (inj : Function.Injective ι) : Function.Injective (image ι) := by
  intro A B eq
  ext t
  simpa only [mem_image_of_mem,mem_image,inj.eq_iff,exists_eq_right] using
    (show ι t ∈ A.image ι ↔ ι t ∈ B.image ι by rw [eq])

theorem renameVerts (ι : V → D) (G : Edges V) :
    verts (rename ι G) = (verts G).image ι := by
  ext y
  simp only [memV,rename,mem_image]
  grind

theorem renameSimple (inj : Function.Injective ι) (s : Simple G) : Simple (rename ι G) := by
  intro e i
  obtain ⟨b,j,rfl⟩ := mem_image.mp i
  rw [card_image_of_injective _ inj,s _ j]

theorem renameMatch (inj : Function.Injective ι) (m : Match G M) :
    Match (rename ι G) (rename ι M) := by
  refine ⟨image_mono _ m.sub,renameSimple inj m.two,?_⟩
  intro e f t i j a b
  obtain ⟨A,p,rfl⟩ := mem_image.mp i
  obtain ⟨B,q,rfl⟩ := mem_image.mp j
  obtain ⟨u,r,rfl⟩ := mem_image.mp a
  obtain ⟨v,k,h⟩ := mem_image.mp b
  rw [inj h] at k
  rw [m.uniq p q r k]

theorem renamePM (inj : Function.Injective ι) (m : PM G X M) :
    PM (rename ι G) (X.image ι) (rename ι M) :=
  ⟨renameMatch inj m.1, by rw [renameVerts,m.2]⟩

theorem unrenamePM (inj : Function.Injective ι) {N : Edges D}
    (m : PM (rename ι G) (X.image ι) N) :
    ∃ M, PM G X M ∧ N = rename ι M := by
  let A := G.filter fun e => e.image ι ∈ N
  have eq : N = rename ι A := by
    ext e
    constructor
    · intro h
      obtain ⟨a,b,rfl⟩ := mem_image.mp (m.1.sub h)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨b,h⟩,rfl⟩
    intro h
    obtain ⟨a,b,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp b).2
  refine ⟨A,⟨⟨filter_subset _ _,?_,?_⟩,?_⟩,eq⟩
  · intro a h
    rw [← card_image_of_injective _ inj]
    exact m.1.two _ (mem_filter.mp h).2
  · intro e f t i j a b
    exact edgeEmbedding inj (m.1.uniq (mem_filter.mp i).2 (mem_filter.mp j).2
      (mem_image_of_mem ι a) (mem_image_of_mem ι b))
  apply edgeEmbedding inj
  rw [← renameVerts,← eq,m.2]

theorem renameFC (inj : Function.Injective ι) (f : FC G X) :
    FC (rename ι G) (X.image ι) := by
  refine ⟨f.1.image _,?_⟩
  intro y i
  obtain ⟨x,j,rfl⟩ := mem_image.mp i
  obtain ⟨M,m⟩ := f.2 x j
  have e : (X.erase x).image ι = (X.image ι).erase (ι x) := by
    ext t
    simp only [mem_image,mem_erase]
    grind
  rw [← e]
  exact ⟨_,renamePM inj m⟩

theorem intersectionSize (inj : Function.Injective ι) (F M : Edges V) :
    (rename ι F ∩ rename ι M).card = (F ∩ M).card := by
  have e : rename ι F ∩ rename ι M = rename ι (F ∩ M) := by
    ext t
    have h := edgeEmbedding inj
    simp only [rename,mem_image,mem_inter]
    grind
  rw [e,rename,card_image_of_injective _ (edgeEmbedding inj)]

end C3
