module
public import VectorBounds

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def HasCutwidth (G : Edges V) (X : Finset V) (k : ℕ) :=
  Chain (fun S => (boundary G S).card ≤ k) 1 ∅ X

theorem intervalBound (g : Simple G) (a : S ⊆ U) (b : U ⊆ T)
    (l : (boundary G S).card ≤ n) (r : (boundary G T).card ≤ n) (k : (T \ S).card ≤ h) :
    (boundary G U).card ≤ 2*n+h^2 := by
  let R := T \ S
  let P := (R ×ˢ R).image fun p => ({p.1,p.2} : Finset V)
  have sub : boundary G U ⊆ boundary G S ∪ boundary G T ∪ P := by
    intro e t
    obtain ⟨x,i,y,j,u,rfl⟩ := crossPairIn g t
    by_cases s : x ∈ S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨u.2,(pairCross u.1).mpr (.inl ⟨s,fun h => j (a h)⟩)⟩))
    by_cases v : y ∈ T
    · exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨mem_sdiff.mpr ⟨b i,s⟩,mem_sdiff.mpr ⟨v,fun h => j (a h)⟩⟩,rfl⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨u.2,(pairCross u.1).mpr (.inl ⟨b i,v⟩)⟩))
  have t : P.card ≤ h^2 := card_image_le.trans (by
    rw [card_product,pow_two]; exact Nat.mul_le_mul k k)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add l r)) t))

theorem unitSteps {P : Finset V → Prop} (s : S ⊆ T) (p : ∀ U, S ⊆ U → U ⊆ T → P U) :
    Chain P 1 S T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases eq : T ⊆ S
    · exact jump s (by simp [Subset.antisymm s eq])
    obtain ⟨x,j,n⟩ := not_subset.mp eq
    have u : S ⊆ T.erase x :=
      fun _ i => mem_erase.mpr ⟨fun e => n (e ▸ i),s i⟩
    have t := erase_subset x T
    apply concat (p _ u t) (ih _ (erase_ssubset j) u (fun _ a b => p _ a (b.trans t)))
    exact jump t ((card_le_card (show T \ T.erase x ⊆ {x} by intro y; simp; grind)).trans
      (card_singleton _).le)

theorem chainCutwidth (c : Chain (BoundedShore G W X x y h) (width h) ∅ X) :
    HasCutwidth (Hgraph G X) X (2*D₀ h+(width h)^2) := by
  let H := Hgraph G X
  obtain ⟨s,v⟩ := allowedData G X
  let P (U) := (boundary H U).card ≤ 2*D₀ h + (width h)^2
  refine c (fun S T => (boundary H S).card ≤ D₀ h → (boundary H T).card ≤ D₀ h →
    Chain P 1 S T) ?_ ?_ (by simp [emptyBoundary]) (by rw [fullBoundary s v]; simp)
  · exact fun _ _ sub k a b => unitSteps sub fun _ i j => intervalBound s i j a b k
  intro S U T u l r a b
  have k := u.2
  exact concat (show P U by unfold P H; omega) (l a k) (r k b)

theorem allowedCutwidth (base : SplitFreeCase V h) (g : Simple G) (v : verts G ⊆ X)
    (p : Elementary G X) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (m : PM G (X \ {x,y}) M) (ok : Score G X M h) :
    HasCutwidth (Hgraph G X) X (2*D₀ h+(width h)^2) :=
  chainCutwidth (restoreWidth base g v p i j n m ok)

end C3
