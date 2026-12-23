module
public import ForcedLinks

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {rank : V → ℕ} {cost : V → ℤ} {lo hi : ℕ → V} {i j r : ℕ}

def shortPath (G : Edges V) (X : Finset V) (a b : V) : Option V → Prop
  | none => adj G a b
  | some z => z ∈ X ∧ adj G a z ∧ adj G z b

def K33Subdivision (G : Edges V) (X : Finset V) :=
  ∃ (A B : Fin 3 → V) (mid : Fin 3 → Fin 3 → Option V),
    Function.Injective A ∧ Function.Injective B ∧
    (∀ i, A i ∈ X ∧ B i ∈ X) ∧ (∀ i j, A i ≠ B j) ∧
    (∀ i j, shortPath G X (A i) (B j) (mid i j)) ∧
    (∀ i j z, mid i j = some z → ∀ k, z ≠ A k ∧ z ≠ B k) ∧
    ∀ i j u v z, mid i j = some z → mid u v = some z → i = u ∧ j = v

def interiorHigh (hi : ℕ → V) (i j : Fin 3) :=
  if i.val = 0 ∧ j.val = 2 then some (hi 5)
  else if i.val = 2 ∧ j.val = 0 then some (hi 9)
  else none

theorem centralPaths (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X)
    (i j : Fin 3) :
    shortPath G X (lo (i.val+6)) (hi (j.val+6)) (interiorHigh hi i j) := by
  have h := lowContacts (i := i.val+6) g p (by omega) (by omega)
    ((propagateLow g p (by omega) (by omega)).trans (by decide))
  unfold interiorHigh
  split
  next t =>
    rw [t.1] at h
    rw [t.1,t.2]
    exact ⟨(highAt g (i := 5) (by decide) (by decide)).1,h.1,
      forceSpan (i := 6) g p (by decide) (by decide)⟩
  next a =>
    split
    next t =>
      rw [t.1] at h
      rw [t.1,t.2]
      exact ⟨(highAt g (i := 9) (by decide) (by decide)).1,h.2,
        adjSym (forceSpan (i := 7) g p (by decide) (by decide))⟩
    next b =>
      rw [shortPath]
      rcases lt_trichotomy i.val j.val with l|l|l
      · rw [show j.val+6 = i.val+6+1 by omega]
        exact h.2
      · rw [← l]
        exact (geoLayer g (i := i.val+6) (by omega) (by omega)).2.2.2.2.1
      rw [show j.val+6 = i.val+6-1 by omega]
      exact h.1

theorem geometrySubdivision (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X) :
    K33Subdivision G X := by
  have a (i : Fin 3) := lowAt g (i := i.val+6) (by omega) (by omega)
  have b (i : Fin 3) := highAt g (i := i.val+6) (by omega) (by omega)
  have f := (highAt g (i := 5) (by decide) (by decide)).2
  have h := (highAt g (i := 9) (by decide) (by decide)).2
  refine ⟨fun i => lo (i.val+6),fun j => hi (j.val+6),interiorHigh hi,?_,?_,
    fun i => ⟨(a i).1,(b i).1⟩,?_,centralPaths g p,?_,?_⟩
  · intro i j eq
    have u := congrArg rank eq
    dsimp only at u
    rw [(a i).2,(a j).2] at u
    omega
  · intro i j eq
    have u := congrArg rank eq
    dsimp only at u
    rw [(b i).2,(b j).2] at u
    omega
  · intro i j eq
    have u := congrArg rank eq
    dsimp only at u
    rw [(a i).2,(b j).2] at u
    have s : i = j := by omega
    subst j
    exact (geoLayer g (i := i.val+6) (by omega) (by omega)).2.2.2.2.1.1 eq
  · intro i j z m k
    have u := (a k).2
    have v := (b k).2
    have s : rank z = 5 ∨ rank z = 9 := by
      unfold interiorHigh at m
      split_ifs at m <;> grind
    dsimp only
    grind
  intro i j u v z e d
  unfold interiorHigh at e d
  split_ifs at e d <;> grind

theorem brickSubdivision (g : Simple G) (v : verts G ⊆ X)
    (p : ThreeConnected G X) (bc : Bicritical G X)
    (size : 8430 < X.card) (z : Z ⊆ X) (two : Z.card = 2)
    (m : PM G (X \ Z) M) (ok : Score G X M 2) : K33Subdivision G X := by
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp two
  have i := z (mem_insert_self _ _)
  have j : y ∈ X := z (by simp)
  obtain ⟨u,k,_,e⟩ := avoidTwo p (empty_subset _) (by simp) i (by simp)
  obtain ⟨F,f,_⟩ := brickPair bc i k e
  have b : Brick G X := ⟨g,v,⟨_,f⟩,p,bc⟩
  obtain ⟨rank,cost,lo,hi,r⟩ := brickGeometry b m i j n ok size
  exact geometrySubdivision r p

theorem subdivisionFreeCeiling (g : Simple G) (v : verts G ⊆ X)
    (p : ThreeConnected G X) (bc : Bicritical G X)
    (z : Z ⊆ X) (two : Z.card = 2) (m : PM G (X \ Z) M) (ok : Score G X M 2)
    (free : ¬K33Subdivision G X) : X.card ≤ 8430 :=
  le_of_not_gt fun l => free (brickSubdivision g v p bc l z two m ok)

end C3
