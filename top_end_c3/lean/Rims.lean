module
public import ClippedCount

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

variable {C D : Edges V}

def Side (L : Edges V) (X U : Finset V) := ∃ S ∈ L, U = S ∨ U = X \ S

def Rim (L : Edges V) (X : Finset V) (pot : V → ℚ) (zt : Finset V → ℚ)
    (h : ℕ) (U : Finset V) :=
  Side L X U ∧ ∃ t, AtRim L X U zt t ∧ IsLow L pot zt h X t

def outermost (D : Edges V) := D.filter fun U => U.Nonempty ∧ ∀ T ∈ D, U ⊆ T → T ⊆ U

theorem maximalCover (i : U ∈ D) (j : x ∈ U) : ∃ T ∈ outermost D, U ⊆ T := by
  obtain ⟨T,q,v⟩ := exists_max_image (D.filter (U ⊆ ·)) card
    ⟨U,mem_filter.mpr ⟨i,Subset.refl _⟩⟩
  obtain ⟨b,s⟩ := mem_filter.mp q
  exact ⟨_,mem_filter.mpr ⟨b,⟨x,s j⟩,fun R r t =>
    (eq_of_subset_of_card_le t (v R (mem_filter.mpr ⟨r,s.trans t⟩))).symm.subset⟩,s⟩

theorem maximalVertices (D : Edges V) : verts (outermost D) = verts D := by
  refine Subset.antisymm (vmono (filter_subset _ _)) ?_
  intro x i
  obtain ⟨U,q,j⟩ := memV.mp i
  obtain ⟨T,v,p⟩ := maximalCover q j
  exact memV.mpr ⟨_,v,p j⟩

theorem sideCompare (l : Laminar L) (d : Dual G X L w pot zt) (a : Side L X S) (b : Side L X T)
    (p : x ∈ X \ (S ∪ T)) : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  obtain ⟨A,i,u⟩ := a
  obtain ⟨B,j,v⟩ := b
  have xA := (d.1 A i).1
  have xB := (d.1 B j).1
  have c := l _ i _ j
  have t (S T : Finset V) : Disjoint S T ↔ ∀ x ∈ S, x ∉ T := disjoint_left
  simp only [t] at c ⊢
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> rcases c with h|h|h <;>
    simp only [Finset.subset_iff,mem_sdiff,mem_union] at * <;> grind

theorem maximalApart (l : Laminar L) (d : Dual G X L w pot zt) (side : ∀ S ∈ D, S.Nonempty → Side L X S)
    (p : x ∈ X \ verts D) : ∀ U ∈ outermost D, ∀ T ∈ outermost D, U ≠ T → Disjoint U T := by
  intro U u T t ne
  obtain ⟨i,a,b⟩ := mem_filter.mp u
  obtain ⟨j,c,last⟩ := mem_filter.mp t
  have n : x ∈ X \ (U ∪ T) := mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,fun r =>
    (mem_sdiff.mp p).2 ((mem_union.mp r).elim (fun k => memV.mpr ⟨_,i,k⟩)
      (fun k => memV.mpr ⟨_,j,k⟩))⟩
  rcases sideCompare l d (side _ i a) (side _ j c) n with s|s|s
  · exact (ne (Subset.antisymm s (b _ j s))).elim
  · exact (ne (Subset.antisymm (last _ i s) s)).elim
  exact s

theorem trimRim (l : Reduced X L a) (d : Dual G X L w pot zt) (i : a ∈ X)
    (t' : TrimEnd L X zt x U t) (low : IsLow L pot zt h X t) (ne : U.Nonempty) :
    Rim L X pot zt h U := by
  rcases t' with ⟨rfl,_⟩|⟨_,T,q,b⟩
  · simp at ne
  refine ⟨⟨T,q,b.imp And.left And.left⟩,t,?_,low⟩
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rimIn l i q
  exact rimOut l d q

theorem rimCross (d : Dual G X L w pot zt)
    (one : ∀ S ∈ L, (boundary F S).card = 1) (f : PM G X F) (q : Side L X U) :
    U ⊆ X ∧ (boundary F U).card = 1 := by
  obtain ⟨S,p,rfl|rfl⟩ := q
  · exact ⟨(d.1 _ p).1,one _ p⟩
  exact ⟨sdiff_subset,by rw [complementBoundary f.1.two f.2.subset,one S p]⟩

theorem crossingCount (m : Match G M) (U : Finset V) : (boundary M U).card ≤ U.card := by
  have b := shoreCount m U
  have t := card_le_card (show verts M ∩ U ⊆ U from inter_subset_right)
  omega

theorem fourBounds (m : Match G M) (s : S.card ≤ B₀ h) (t : T.card ≤ B₀ h)
    (a : boundary M X = ∅) (b : boundary M U = ∅)
    (c : C ⊆ ({S,T,X,U} : Edges V)) :
    C.card ≤ 4 ∧ (∑ R ∈ C, (boundary M R).card) ≤ 2*B₀ h := by
  constructor
  · refine (card_le_card c).trans ?_
    have := card_insert_le S ({T,X,U} : Edges V)
    have := card_insert_le T ({X,U} : Edges V)
    have := card_insert_le X ({U} : Edges V)
    rw [card_singleton] at this; omega
  let f (R) := (boundary M R).card
  have ad (Q : Edges V) (R : Finset V) : ∑ D ∈ insert R Q, f D ≤ f R + ∑ D ∈ Q, f D := by
    by_cases l : R ∈ Q
    · rw [insert_eq_of_mem l]; omega
    rw [sum_insert l]
  apply (sum_le_sum_of_subset c).trans
  have a1 := ad {T,X,U} S
  have a2 := ad {X,U} T
  have a3 := ad {U} X
  rw [sum_singleton] at a3
  have sx : f S ≤ B₀ h := (crossingCount m S).trans s
  have tx : f T ≤ B₀ h := (crossingCount m T).trans t
  have z : f X = 0 := by simp [f,a]
  have w : f U = 0 := by simp [f,b]
  change (∑ D ∈ ({S,T,X,U} : Edges V), f D) ≤ _
  omega

end C3
