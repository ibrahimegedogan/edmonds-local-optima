module
public import CrossingSets

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def states (G H : Edges V) (X S : Finset V) (h : ℕ) :=
  (H.powerset.filter fun A => Score G X A h).image (vector G X S)

theorem vecOffIndex (j : A ∉ indices G X S) (W : Edges V) : vector G X S W A = 0 := by
  have z : conditional G X S A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro F u
    obtain ⟨p,r⟩ := mem_filter.mp u
    exact j (indexMem.mpr ⟨F,memCompletions.mp p,r⟩)
  simp [vector,z]

theorem stateCount (b : (boundary (Hgraph G X) S).card ≤ D₀ h) (H : Edges V) :
    (states G H X S h).card ≤ (h+1)^(2^(D₀ h)) := by
  let I := indices G X S
  let encode (v : Edges V → ℕ) (i : I) : Fin (h+1) := ⟨min (v i.val) h,by omega⟩
  have bound (v) (i : v ∈ states G H X S h) (J : Edges V) :
      v J ≤ h ∧ (J ∉ I → v J = 0) := by
    obtain ⟨A,j,rfl⟩ := mem_image.mp i
    exact ⟨vecLe (mem_filter.mp j).2 _ _,fun t => vecOffIndex t A⟩
  have r : (states G H X S h).card ≤ (univ : Finset (I → Fin (h+1))).card := by
    apply card_le_card_of_injOn encode (fun _ _ => mem_univ _)
    intro a u c v eq
    funext J
    obtain ⟨p,q⟩ := bound _ u J
    obtain ⟨m,n⟩ := bound _ v J
    by_cases j : J ∈ I
    · have t := congrArg Fin.val (congrFun eq ⟨J,j⟩)
      simpa [encode,min_eq_left p,min_eq_left m] using t
    exact (q j).trans (n j).symm
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at r
  exact r.trans (Nat.pow_le_pow_right (by omega) (indexBound b))

def shoreCodes (R : Edges V) (h : ℕ) := (range (D₀ h+1)).biUnion fun k => R.powersetCard k

theorem codeSize (R : Edges V) (h : ℕ) :
    (shoreCodes R h).card ≤ ∑ k ∈ range (D₀ h+1), R.card.choose k :=
  card_biUnion_le.trans (by simp [card_powersetCard])

theorem fullBoundary (g : Simple G) (v : verts G ⊆ X) : boundary G X = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e i
  obtain ⟨j,c⟩ := mem_filter.mp i
  exact crossesOutside (g _ j) c (fun _ k => v (memV.mpr ⟨_,j,k⟩))

theorem emptyBoundary (G : Edges V) : boundary G ∅ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ k => by
    have r := (mem_filter.mp k).2; simp [crosses] at r

theorem basisConnected (g : Simple G) (v : verts G ⊆ X) (i : x ∈ X)
    (r : Determines G X x) : Connected G X := by
  have eq (U) (c : Closed G X U) (j : x ∈ U) : U = X := by
    apply decodeUnique r c.1 (Subset.refl _) j i
    rw [fullBoundary g v]
    apply eq_empty_iff_forall_notMem.mpr
    intro e t
    obtain ⟨a,k,b,n,l,_⟩ := crossPairIn g t
    exact n (c.2 _ k _ (v (memV.mpr ⟨_,l.2,by simp⟩)) l)
  refine ⟨⟨_,i⟩,fun U c ne => eq U c ?_⟩
  by_contra n
  have w := eq _ (closedRest c) (mem_sdiff.mpr ⟨i,n⟩)
  obtain ⟨a,j⟩ := ne
  exact (mem_sdiff.mp (w.symm.subset (c.1 j))).2 j

theorem spanningCode (p : Elementary G X) (i : x ∈ X) (h : ℕ) :
    ∃ R ⊆ Hgraph G X, Connected R X ∧ R.card < X.card ∧ Determines R X x ∧
      (∀ S, (boundary (Hgraph G X) S).card ≤ D₀ h → boundary R S ∈ shoreCodes R h) ∧
      ∀ S T, S ⊆ X → T ⊆ X → x ∈ S → x ∈ T → boundary R S = boundary R T → S = T := by
  obtain ⟨R,r,b,d⟩ := cutBasis p.2 i
  obtain ⟨g,v⟩ := allowedData G X
  refine ⟨R,r,basisConnected (fun _ j => g _ (r j)) ((vmono r).trans v) i d,b,d,?_,
    fun _ _ => decodeUnique d⟩
  intro S q
  have t := (card_le_card (show boundary R S ⊆ boundary (Hgraph G X) S from
    filter_subset_filter _ r)).trans q
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le t),
    mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩

theorem dominate {C : Edges V} (w : Finset V → ℕ) (s : S ⊆ X) (t : S ⊆ T)
    (va : verts A ⊆ S) (vc : verts C ⊆ S) (out : ∀ e ∈ B, ¬ e ⊆ S)
    (same : vector G X S A = vector G X S C) (high : gain w A ≤ gain w C)
    (ok : Score G X (A ∪ B) h) :
    Score G X (C ∪ B) h ∧ vector G X T (A ∪ B) = vector G X T (C ∪ B) ∧
      gain w (A ∪ B) ≤ gain w (C ∪ B) := by
  have eq := vectorStep s t va vc out same
  refine ⟨(scoreVector (S := T)).mpr (by rw [← eq]; exact vecLe ok T),eq,?_⟩
  have add (U) (v : verts U ⊆ S) : gain w (U ∪ B) = gain w U + gain w B :=
    sum_union (disjoint_left.mpr fun _ i j => out _ j (fun _ k => v (memV.mpr ⟨_,i,k⟩)))
  rw [add _ va,add _ vc]
  exact Nat.add_le_add_right high _

end C3
