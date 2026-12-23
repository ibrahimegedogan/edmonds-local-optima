module
public import StripWindows

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {i j r s : ℕ} {u v w : Rail}

def sparseTriple (S : Finset Rail) (i : ℕ) :=
  ¬(posV i ∈ S ∧ posV (i+1) ∈ S) ∧ ¬(posV i ∈ S ∧ posV (i+2) ∈ S) ∧
    ¬(posV (i+1) ∈ S ∧ posV (i+2) ∈ S)

theorem sparseSide {S : Finset Rail} (t : Tight (strip k) (stripX k) S)
    (a : i < k+4) (s : sparseTriple S 0) : sparseTriple S i := by
  induction i with
  | zero => exact s
  | succ i ih =>
    have p := ih (by omega)
    have b := bridgeSide t a
    have u := majorityWindow t (show i < k+4 by omega)
    have v := majorityWindow t a
    unfold sparseTriple at *
    unfold agrees at *
    grind

theorem sparseBound {S : Finset Rail} (t : Tight (strip k) (stripX k) S)
    (a : S ⊆ stripX k) (s : sparseTriple S 0) : S.card ≤ 1 := by
  let M : Edges Rail := insert {posV 0,posV 1} (railPairs (range (k+4)) (bypass 0 1))
  have m : PM (strip k) (stripX k) M := stepPM (by decide) (by omega) (by decide)
  have eq : inside M S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e l
    obtain ⟨p,q⟩ := mem_filter.mp l
    rcases mem_insert.mp p with rfl|p
    · exact s.1 ⟨q (mem_insert_self _ _),q (by simp)⟩
    obtain ⟨i,h,rfl⟩ := mem_image.mp p
    have u : negV i ∈ S := q (mem_insert_self _ _)
    have v : posV (i+2) ∈ S := q (by simp [bypass])
    have c := sparseSide t (mem_range.mp h) s
    have b := majorityWindow t (mem_range.mp h)
    unfold sparseTriple at c
    unfold agrees at b
    grind
  have h := shoreCount m.1 S
  rw [m.2,inter_eq_right.mpr a,eq,card_empty,t _ m] at h
  omega

theorem stripNoSplit {M : Edges Rail} (k) (S) : ¬Split (strip k) M (stripX k) S := by
  rintro ⟨a,_,l,r,t,_⟩
  by_cases s : sparseTriple S 0
  · have := sparseBound t a s
    omega
  have u : Tight (strip k) (stripX k) (stripX k \ S) := by
    intro F f
    have eq : boundary F (stripX k \ S) = boundary F S := by
      ext e
      simp only [boundary,mem_filter]
      apply and_congr_right
      intro p
      obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (f.1.two _ p)
      have xj := f.2.subset (memV.mpr ⟨_,p,mem_insert_self _ _⟩)
      have yj := f.2.subset (memV.mpr ⟨_,p,(by simp : y ∈ ({x,y} : Finset Rail))⟩)
      simp [pairCross n,xj,yj]
      tauto
    rw [eq]
    exact t _ f
  have b : sparseTriple (stripX k \ S) 0 := by
    simp only [sparseTriple,mem_sdiff] at *
    tauto
  have := sparseBound u sdiff_subset b
  omega

theorem stripNoOne (a : 2 ≤ k) {M : Edges Rail} {Z : Finset Rail}
    (s : Z ⊆ stripX k) (b : Z.card = 2) (m : PM (strip k) (stripX k \ Z) M) :
    ¬Score (strip k) (stripX k) M 1 := by
  intro ok
  obtain ⟨u,v,d,rfl⟩ := card_eq_two.mp b
  have c := stripBrick k
  have one : ScoreOne (strip k) (stripX k) M := by
    rintro e i f j ⟨F,p,t,w⟩
    exact card_le_one.mp (ok F p) e (mem_inter.mpr ⟨t,i⟩) f (mem_inter.mpr ⟨w,j⟩)
  have l := bicriticalEight c.1 c.2.1 c.2.2.1 c.2.2.2.2
    (s (mem_insert_self _ _)) (s (by simp)) d m one (stripNoSplit _)
  rw [stripOrder] at l
  omega

end C3
