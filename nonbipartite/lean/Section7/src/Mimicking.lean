module
public import GridBall
public import MatchingLinks

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Grid

open Site Separator
variable {m k : ℕ} {V : Type} {G : SimpleGraph V} {I : Set V}
variable {L R : Finset V}

/-- Translate the two selections into a single subset of the terminal set. -/
theorem subsetTest (b : Balanced G I L R) (U : Finset V) (sub : U ⊆ L ∪ R) :
    (∃ M, PM G (I ∪ ↑U) M) ↔ (U ∩ L).card = (U ∩ R).card := by
  rw [← b.exactCount _ inter_subset_right _ inter_subset_right]
  unfold accepts
  rw [Set.union_assoc,← coe_union,← inter_union_distrib_left,inter_eq_left.mpr sub]

theorem decode (f : Fin m → V) {A : Finset V} (l : A ⊆ univ.image f) :
    ∃ T : Finset (Fin m), A = T.image f := by
  refine ⟨univ.filter (fun i => f i ∈ A),?_⟩
  ext v
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp (l h)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  intro h
  obtain ⟨_,t,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp t).2

theorem balancedPins (p : 0 < k) {G : SimpleGraph (Site m k)}
    (test : ∀ A B : Finset (Fin m), (∃ M, PM G (target p A B) M) ↔ A.card = B.card)
    : Balanced G (K m k) (pins p false univ) (pins p true univ) := by
  refine ⟨pinDisjoint _ _ _,?_,?_⟩
  · intro v l
    rcases mem_union.mp l with h|h <;> obtain ⟨_,_,rfl⟩ := mem_image.mp h <;>
      rintro ⟨_,_,_,e⟩ <;> cases e
  intro A l B r
  obtain ⟨U,rfl⟩ := decode (tip p false) l
  obtain ⟨W,rfl⟩ := decode (tip p true) r
  change (∃ M, PM _ (target p U W) M) ↔ (pins p false U).card = (pins p true W).card
  rw [pinCard,pinCard,test]

theorem gridSignature (p : 0 < k) (U : Finset (Site m k))
    (sub : U ⊆ pins p false univ ∪ pins p true univ) :
    (∃ M, PM (network m p) (K m k ∪ ↑U) M) ↔
      (U ∩ pins p false univ).card = (U ∩ pins p true univ).card :=
  subsetTest (balancedPins p (signature p)) U sub

theorem exteriorSignature (p : 0 < k) (U : Finset (Site m k))
    (sub : U ⊆ (ports (ambient m p) (ball m p) (K m k)).toFinset) :
    (∃ M, PM (ambient m p) ((C (ambient m p) (base 3) \ ball m p) ∪ ↑U) M) ↔
      (U ∩ pins p false univ).card = (U ∩ pins p true univ).card := by
  rw [exterior]
  rw [boundary,Finset.toFinset_coe] at sub
  exact subsetTest (balancedPins p (embeddedSignature p)) U sub

/-- Labels are distinct across both sides. All remaining vertices are internal. -/
def Mimics (p : 0 < k) (G : SimpleGraph V) (e : Bool × Fin m ↪ V) :=
  ∀ A B : Finset (Fin m),
    accepts G (Set.range e)ᶜ (A.image (fun i => e (false,i))) (B.image (fun i => e (true,i))) ↔
    ∃ M, PM (network m p) (target p A B) M

theorem mimickingBound [Fintype V] {p : 0 < k} {e : Bool × Fin m ↪ V}
    (h : Mimics p G e) : m ≤ 4*(treewidth G + 1) := by
  let f (s : Bool) (i : Fin m) := e (s,i)
  let side (s : Bool) := univ.image (f s)
  have inj (s) : Function.Injective (f s) := fun _ _ q => (Prod.mk.inj (e.injective q)).2
  have sz (s) : (side s).card = m := by simp [side,card_image_of_injective _ (inj _)]
  apply treewidthBound (I := (Set.range e)ᶜ) _ (sz false) (sz true)
  constructor
  · refine disjoint_left.mpr ?_
    intro v l r
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    obtain ⟨j,_,q⟩ := mem_image.mp r
    cases e.injective q
  · intro v l
    rcases mem_union.mp l with a|a <;> obtain ⟨i,_,rfl⟩ := mem_image.mp a <;>
      exact fun t => t ⟨_,rfl⟩
  intro A l B r
  obtain ⟨U,rfl⟩ := decode (f false) l
  obtain ⟨W,rfl⟩ := decode (f true) r
  rw [card_image_of_injective _ (inj false),card_image_of_injective _ (inj true)]
  exact (h U W).trans (signature p U W)

end Blossom.Grid
