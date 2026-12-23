module
public import StripGraph

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {i j r s : ℕ} {u v w : Rail}

theorem tripleSurvivor {T : Finset Rail} (small : T.card ≤ 2) (i : ℕ) :
    ∃ j, i ≤ j ∧ j ≤ i+2 ∧ posV j ∉ T := by
  by_contra! no
  have s : ({posV i,posV (i+1),posV (i+2)} : Finset Rail) ⊆ T := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨no _ le_rfl (by omega),no _ (by omega) (by omega),no _ (by omega) le_rfl⟩
  have a := (card_le_card s).trans small
  simp at a

theorem stripThree (k) : ThreeConnected (strip k) (stripX k) := by
  refine ⟨by rw [stripOrder]; omega,?_⟩
  intro T _ small
  let X := stripX k \ T
  obtain ⟨r,_,b,h⟩ := tripleSurvivor small 0
  have rX : posV r ∈ X := mem_sdiff.mpr ⟨posBand.mpr (by omega),h⟩
  refine ⟨⟨_,rX⟩,?_⟩
  intro S c ne
  have rel (u v) (i : u ∈ X) (j : v ∈ X) (a : adj (strip k) u v) : u ∈ S ↔ v ∈ S :=
    ⟨fun t => c.2 _ t _ j a,fun t => c.2 _ t _ i (adjSym a)⟩
  have pos (i) (p : posV i ∈ X) : posV i ∈ S ↔ posV r ∈ S := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have m := posBand.mp (mem_sdiff.mp p).1
      by_cases t : i ≤ 2
      · by_cases n : i = r
        · rw [n]
        exact rel _ _ p rX (bandPP m (by omega) (by omega) (by omega) n)
      obtain ⟨j,a,l,d⟩ := tripleSurvivor small (i-3)
      have q : posV j ∈ X := mem_sdiff.mpr ⟨posBand.mpr (by omega),d⟩
      exact (rel _ _ p q (bandPP m (by omega) (by omega) (by omega) (by omega))).trans
        (ih j (by omega) q)
  have any (u) (i : u ∈ X) : u ∈ S ↔ posV r ∈ S := by
    rcases bandCases (mem_sdiff.mp i).1 with ⟨j,a,rfl⟩|⟨j,_,rfl⟩
    · obtain ⟨l,b,h,n⟩ := tripleSurvivor small j
      have p : posV l ∈ X := mem_sdiff.mpr ⟨posBand.mpr (by omega),n⟩
      exact (rel _ _ i p (bandNP a b h)).trans (pos _ p)
    exact pos _ i
  obtain ⟨x,i⟩ := ne
  exact Subset.antisymm c.1 fun _ j => (any _ j).mpr ((any _ (c.1 i)).mp i)

def railPairs (D : Finset ℕ) (p : ℕ → ℕ) :=
  D.image fun i => ({negV i,posV (p i)} : Finset Rail)

theorem railMatching {D : Finset ℕ} {p : ℕ → ℕ}
    (edges : ∀ i ∈ D, adj (strip k) (negV i) (posV (p i))) (inj : Set.InjOn p ↑D) :
    PM (strip k) (D.image negV ∪ D.image (posV ∘ p)) (railPairs D p) := by
  constructor
  · constructor
    · intro e m
      obtain ⟨i,t,rfl⟩ := mem_image.mp m
      exact (edges _ t).2
    · intro e m
      obtain ⟨i,t,rfl⟩ := mem_image.mp m
      exact card_pair (negPos _ _)
    intro e f x a b i j
    obtain ⟨r,t,rfl⟩ := mem_image.mp a
    obtain ⟨s,u,rfl⟩ := mem_image.mp b
    simp only [mem_insert,mem_singleton] at i j
    have h : r = s := by
      rcases i with rfl|rfl <;> simp at j
      · exact j
      exact inj t u j
    rw [h]
  ext x
  simp only [memV,railPairs,mem_image,mem_union,Function.comp_apply]
  grind

def bypass (a b i : ℕ) := if i < a then i else if i+1 < b then i+1 else i+2

theorem stripDeletePos (d : i < j) (b : j < k+6) :
    HasPM (strip k) (stripX k \ {posV i,posV j}) := by
  let D := range (k+4)
  have ij : Set.InjOn (bypass i j) ↑D := by
    intro x _ y _ e
    unfold bypass at e
    split_ifs at e <;> omega
  have a (s) (p : s ∈ D) : adj (strip k) (negV s) (posV (bypass i j s)) := by
    apply bandNP (mem_range.mp p) <;> unfold bypass <;> split_ifs <;> omega
  have eq : D.image negV ∪ D.image (posV ∘ bypass i j) = stripX k \ {posV i,posV j} := by
    apply eq_of_subset_of_card_le
    · intro x t
      rcases mem_union.mp t with r|r
      · obtain ⟨s,q,rfl⟩ := mem_image.mp r
        simp [stripX,show s < k+4 from mem_range.mp q]
      obtain ⟨s,q,rfl⟩ := mem_image.mp r
      have := mem_range.mp q
      simp [stripX,bypass]
      split_ifs <;> omega
    have ds : Disjoint (D.image negV) (D.image (posV ∘ bypass i j)) := by
      apply disjoint_left.mpr
      rintro x a t
      obtain ⟨s,_,rfl⟩ := mem_image.mp a
      simp at t
    have sub : ({posV i,posV j} : Finset Rail) ⊆ stripX k := by
      simp [insert_subset_iff,stripX]; omega
    rw [card_union_of_disjoint ds,card_image_of_injective _ negInj,
      card_image_iff.mpr (posInj.comp_injOn ij),card_sdiff_of_subset sub,stripOrder,
      card_pair (fun p => d.ne (posInj p)),show D.card = k+4 from card_range _]
    omega
  exact ⟨_,eq ▸ railMatching a ij⟩

theorem substituteDeletion (_i : u ∈ stripX k) (a : j < k+4) (d : u ≠ negV j)
    (f : ∀ s < k+6, u ≠ posV s → HasPM (strip k) (stripX k \ {u,posV s})) :
    HasPM (strip k) (stripX k \ {u,negV j}) := by
  obtain ⟨s,l,h,t⟩ := tripleSurvivor (T := {u}) (by simp) j
  have n := mem_singleton.not.mp t
  have p : posV s ∈ stripX k := posBand.mpr (by omega)
  have q : negV j ∈ stripX k := negBand.mpr a
  obtain ⟨M,m⟩ := f s (by omega) (Ne.symm n)
  obtain ⟨x,b,e,r⟩ := peelPM m (show negV j ∈ stripX k \ {u,posV s} by simp [q,Ne.symm d])
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at b
  have w := bandNeighbors a l h e (Ne.symm b.2.2)
  refine ⟨_,pmInsert (M := M \ {{negV j,x}}) w (by simp [p,n]) (by simp [b,e.1.symm]) ?_⟩
  have eq : (stripX k \ {u,negV j}) \ {posV s,x} = (stripX k \ {u,posV s}) \ {negV j,x} := by
    ext; simp; tauto
  rw [eq]
  exact r

theorem stripBicritical (k) : Bicritical (strip k) (stripX k) := by
  have flip (u v : Rail) : ({u,v} : Finset Rail) = {v,u} := pair_comm _ _
  have pp (i) (a : i < k+6) (j) (b : j < k+6) (n : posV i ≠ posV j) :
      HasPM (strip k) (stripX k \ {posV i,posV j}) := by
    rcases lt_or_gt_of_ne (fun t => n (by rw [t]) : i ≠ j) with t|t
    · exact stripDeletePos t b
    rw [flip]
    exact stripDeletePos t a
  have one (u) (a : u ∈ stripX k) (j) (b : j < k+6) (n : u ≠ posV j) :
      HasPM (strip k) (stripX k \ {u,posV j}) := by
    rcases bandCases a with ⟨i,l,rfl⟩|⟨i,l,rfl⟩
    · rw [flip]
      exact substituteDeletion (posBand.mpr b) l (Ne.symm n) (pp _ b)
    exact pp _ l _ b n
  intro u a v b n
  rcases bandCases b with ⟨j,l,rfl⟩|⟨j,l,rfl⟩
  · exact substituteDeletion a l n (one u a)
  exact one _ a _ l n

theorem stripBrick (k : ℕ) : Brick (strip k) (stripX k) := by
  obtain ⟨M,m⟩ := stripDeletePos (k := k) (by decide : 0 < 1) (by omega)
  exact ⟨stripSimple k,stripSupport k,⟨_,pmInsert (bandPP (by omega) (by omega) (by omega)
    (by omega) (by decide : (0 : ℕ) ≠ 1)) (posBand.mpr (by omega)) (posBand.mpr (by omega)) m⟩,
    stripThree k,stripBicritical k⟩

end C3
