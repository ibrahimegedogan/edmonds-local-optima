module
public import Trimming

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

def Internal (X U S : Finset V) := S ⊆ U ∨ X \ S ⊆ U
def branchCuts (L : Edges V) (X U : Finset V) := L.filter (Internal X U)

def AtRim (L : Edges V) (X U : Finset V) (zt : Finset V → ℚ) (t : Finset V → ℚ) :=
  ∀ S ∈ L, (Internal X U S → ∀ x ∈ X \ U, t S = label zt x S) ∧
    (¬Internal X U S → ∀ x ∈ U, t S = label zt x S)

theorem rimIn (l : Reduced X L a) (i : a ∈ X) (u : U ∈ L) :
    AtRim L X U zt (along zt U 0) := by
  intro S j
  have no : ¬ X \ S ⊆ U := fun s => (l.2 U u).1 (s (mem_sdiff.mpr ⟨i,(l.2 S j).1⟩))
  simp only [Internal,no,or_false,along,nodePoint,label]
  constructor
  · intro sub x k
    have n : x ∉ S := fun p => (mem_sdiff.mp k).2 (sub p)
    by_cases eq : U = S
    · simp [eq,n]
    simp [eq,n,show ¬U ⊆ S from fun h => eq (Subset.antisymm h sub)]
  intro n x k
  have eq : U ≠ S := fun e => n e.symm.subset
  rcases l.1 _ u _ j with v|v|v
  · simp [eq,v,v k]
  · exact (n v).elim
  simp [eq,disjoint_left.mp v k,show ¬U ⊆ S from fun h => disjoint_left.mp v k (h k)]

theorem rimOut (l : Reduced X L a) (d : Dual G X L w pot zt) (u : U ∈ L) :
    AtRim L X (X \ U) zt (nodePoint zt U) := by
  intro S j
  have sub := (d.1 U u).1
  have eq : X \ S ⊆ X \ U ↔ U ⊆ S := by
    constructor
    · intro p x i
      exact by_contra fun n => (mem_sdiff.mp (p (mem_sdiff.mpr ⟨sub i,n⟩))).2 i
    exact sdiff_subset_sdiff (Subset.refl _) 
  simp only [Internal,eq,nodePoint,label]
  constructor
  · intro p x k
    have z : x ∈ U := by
      obtain ⟨v,n⟩ := mem_sdiff.mp k
      exact by_contra fun b => n (mem_sdiff.mpr ⟨v,b⟩)
    rcases p with p|p
    · have n : x ∉ S := fun i => (mem_sdiff.mp (p i)).2 z
      simp [n,show ¬ U ⊆ S from fun b => n (b z)]
    simp [p,p z]
  intro p x k
  have n : ¬U ⊆ S := fun b => p (.inr b)
  rcases l.1 _ u _ j with v|v|v
  · exact (n v).elim
  · simp [n,show x ∉ S from fun i => (mem_sdiff.mp k).2 (v i)]
  exact (p (.inl fun _ i => mem_sdiff.mpr ⟨(d.1 S j).1 i,disjoint_right.mp v i⟩)).elim

theorem cropLoad (d : Dual G X L w pot zt) (r : AtRim L X U zt t)
    (i : x ∈ U) (j : y ∈ X \ U) (n : x ≠ y) :
    loadCut (branchCuts L X U) zt {x,y} = dz L (label zt x) t ∧ Routes L zt x y t := by
  have e (S) (p : S ∈ L) : t S = label zt y S ∨ t S = label zt x S :=
    (Classical.em (Internal X U S)).imp (fun b => (r S p).1 b _ j) (fun b => (r S p).2 b _ i)
  constructor
  · rw [loadCut,branchCuts,sum_filter,dz]
    apply sum_congr rfl
    intro S p
    by_cases b : Internal X U S
    · rw [ite_eq_left b,(r S p).1 b _ j]
      have z := (d.1 _ p).2.2
      by_cases k : x ∈ S <;> by_cases m : y ∈ S <;>
        simp [label,k,m,pairCross n,abs_of_nonneg z]
    simp [b,(r S p).2 b _ i]
  unfold Routes dz
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S p
  rcases e S p with a|a
  · simp [a]
  simp [a,abs_sub_comm (label zt y S)]

theorem loadInternal (r : AtRim L X U zt t) (g : e.card = 2) (u : e ⊆ U) : loadCut (branchCuts L X U) zt e = loadCut L zt e := by
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp g
  rw [loadCut,branchCuts,sum_filter,loadCut]
  apply sum_congr rfl
  intro S p
  by_cases b : Internal X U S
  · simp [b]
  have eq := ((r S p).2 b x (u (by simp))).symm.trans ((r S p).2 b y (u (by simp)))
  by_cases m : x ∈ S <;> by_cases k : y ∈ S <;>
    simp [label,m,k,pairCross n,b] at eq ⊢ <;> simp_all

theorem loadExternal (r : AtRim L X U zt t) (g : e.card = 2) (u : e ⊆ X \ U) :
    loadCut (branchCuts L X U) zt e = 0 := by
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp g
  apply sum_eq_zero
  intro S p
  obtain ⟨q,b⟩ := mem_filter.mp p
  have eq := ((r S q).1 b x (u (by simp))).symm.trans ((r S q).1 b y (u (by simp)))
  by_cases m : x ∈ S <;> by_cases k : y ∈ S <;>
    simp [label,m,k,pairCross n] at eq ⊢ <;> simp_all

end C3
