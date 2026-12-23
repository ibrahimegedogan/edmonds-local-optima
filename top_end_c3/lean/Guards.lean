module
public import Trimming

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def Chain (P : Finset V → Prop) (k : ℕ) (S T : Finset V) :=
  ∀ R : Finset V → Finset V → Prop,
    (∀ A B, A ⊆ B → (B \ A).card ≤ k → R A B) →
    (∀ A U B, P U → R A U → R U B → R A B) → R S T

theorem jump {P : Finset V → Prop} (s : S ⊆ T) (b : (T \ S).card ≤ k) : Chain P k S T :=
  fun _ j _ => j S T s b

theorem concat {P : Finset V → Prop} (u : P U) (s : Chain P k S U) (t : Chain P k U T) :
    Chain P k S T := fun R j c => c _ _ _ u (s R j c) (t R j c)

theorem chainMap {P Q : Finset V → Prop} (f : Finset V → Finset V)
    (mono : ∀ A B, A ⊆ B → f A ⊆ f B)
    (short : ∀ A B, (f B \ f A).card ≤ (B \ A).card)
    (keep : ∀ A, P A → Q (f A)) (s : Chain P k S T) : Chain Q k (f S) (f T) :=
  s (fun A B => Chain Q k (f A) (f B))
    (fun _ _ a b => jump (mono _ _ a) ((short _ _).trans b))
    (fun _ _ _ u => concat (keep _ u))

def Shore (M : Edges V) (X : Finset V) (x y : V) (U : Finset V) :=
  U ⊆ X ∧ x ∈ U ∧ y ∉ U ∧ U.card % 2 = 1 ∧ boundary M U = ∅

def Fence (G M : Edges V) (X : Finset V) (x y : V) (U : Finset V) :=
  U = ∅ ∨ U = X ∨ Split G M X U ∧ x ∈ U ∧ y ∉ U

def Guarded (G M : Edges V) (X : Finset V) (x y : V) (h : ℕ) (U : Finset V) :=
  Shore M X x y U ∧ ∃ A B, Fence G M X x y A ∧ Fence G M X x y B ∧
    A ⊆ U ∧ U ⊆ B ∧ (inside (boundary (Hgraph G X) U) (B \ A)).card ≤ (width h)^2

def BoundedShore (G M : Edges V) (X : Finset V) (x y : V) (h : ℕ) (U : Finset V) :=
  Shore M X x y U ∧ (boundary (Hgraph G X) U).card ≤ D₀ h

theorem splitGuard (sp : Split G M X U) (a : x ∈ U) (b : y ∉ U) (h : ℕ) :
    Guarded G M X x y h U := by
  have f : Fence G M X x y U := .inr (.inr ⟨sp,a,b⟩)
  refine ⟨⟨sp.1,a,b,sp.2.1,sp.2.2.2.2.2⟩,U,U,f,f,Subset.refl _,Subset.refl _,?_⟩
  have z : inside (boundary (Hgraph G X) U) (U \ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e t
    obtain ⟨u,r⟩ := mem_filter.mp t
    obtain ⟨_,j,k⟩ := not_disjoint_iff.mp (mem_filter.mp (touchingCross u)).2
    exact (mem_sdiff.mp (r j)).2 k
  rw [z,card_empty]; exact Nat.zero_le _

theorem plainGuard (q : Shore M X x y U)
    (b : (boundary (Hgraph G X) U).card ≤ (width h)^2) :
    Guarded G M X x y h U :=
  ⟨q,∅,X,.inl rfl,.inr (.inl rfl),empty_subset _,q.1,(card_le_card (filter_subset _ _)).trans b⟩

theorem allowedData (G : Edges V) (X : Finset V) :
    Simple (Hgraph G X) ∧ verts (Hgraph G X) ⊆ X := by
  refine ⟨?_,(vmono (filter_subset _ _)).trans (insideVerts _ _)⟩
  intro e i
  obtain ⟨_,f,j⟩ := (mem_filter.mp i).2
  exact f.two _ j

theorem reverseFence (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (f : Fence G M X y x U) : Fence G M X x y (X \ U) := by
  rcases f with rfl|rfl|⟨q,a,b⟩
  · exact .inr (.inl (by simp))
  · exact .inl (by simp)
  exact .inr (.inr ⟨otherShore m i j n q,mem_sdiff.mpr ⟨i,b⟩,by simp [a]⟩)

theorem reverseGuard (p : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (q : Guarded G M X y x h U) :
    Guarded G M X x y h (X \ U) := by
  obtain ⟨⟨s,a,b,o,c⟩,A,B,l,r,d,e,k⟩ := q
  have par := pmEven p
  have := card_le_card s
  refine ⟨⟨sdiff_subset,mem_sdiff.mpr ⟨i,b⟩,by simp [a],
    by rw [card_sdiff_of_subset s]; omega,?_⟩,X \ B,X \ A,
    reverseFence m i j n r,reverseFence m i j n l,
    sdiff_subset_sdiff (Subset.refl _) e,sdiff_subset_sdiff (Subset.refl _) d,?_⟩
  · rw [complementBoundary m.1.two (m.2.subset.trans sdiff_subset),c]
  rw [complementBoundary (allowedData G X).1 (allowedData G X).2]
  refine (card_le_card ?_).trans k
  intro f t
  obtain ⟨u,v⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨u,v.trans (by intro x; simp; grind)⟩

theorem reverseChain (p : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (s : Chain (Guarded G M X y x h) k S T) :
    Chain (Guarded G M X x y h) k (X \ T) (X \ S) :=
  s (fun A B => Chain (Guarded G M X x y h) k (X \ B) (X \ A))
    (fun _ _ a b => jump (sdiff_subset_sdiff (Subset.refl _) a)
      ((card_le_card (by intro z; simp; grind)).trans b))
    (fun _ _ _ u a b => concat (reverseGuard p m i j n u) b a)

theorem fenceWidth (p : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (ok : Score G X M h) (q : Fence G M X x y U) :
    (boundary (Hgraph G X) U).card ≤ (2*h+2)^2 := by
  have z : boundary (Hgraph G X) ∅ = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun _ k => by
      have r := (mem_filter.mp k).2; simp [crosses] at r
  rcases q with rfl|rfl|⟨sp,_,_⟩
  · simp [z]
  · have t := complementBoundary (allowedData G U).1 (allowedData G U).2 ∅
    simp only [sdiff_empty,z] at t
    simp [t]
  rw [show 2*h+2 = 2*(h+1) by omega,pow_two]
  exact splitWidth p m i j n sp ok

theorem guardWidth (p : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (ok : Score G X M h) (q : Guarded G M X x y h U) :
    BoundedShore G M X x y h U := by
  obtain ⟨a,A,B,l,r,d,e,k⟩ := q
  let H := Hgraph G X
  have sub : boundary H U ⊆ inside (boundary H U) (B \ A) ∪ (boundary H A ∪ boundary H B) := by
    intro f t
    obtain ⟨x,u,y,v,w,eq⟩ := crossPairIn (allowedData G X).1 t
    subst f
    by_cases b : x ∈ A
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨w.2,
        (pairCross w.1).mpr (.inl ⟨b,fun j => v (d j)⟩)⟩))
    by_cases c : y ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨t,by simp [insert_subset_iff,b,c,e u,show y ∉ A from
        fun j => v (d j)]⟩)
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨w.2,
      (pairCross w.1).mpr (.inl ⟨e u,c⟩)⟩))
  refine ⟨a,(card_le_card sub).trans ((card_union_le _ _).trans ?_)⟩
  rw [D₀,two_mul]
  exact Nat.add_le_add k ((card_union_le _ _).trans
    (Nat.add_le_add (fenceWidth p m i j n ok l) (fenceWidth p m i j n ok r)))

end C3
