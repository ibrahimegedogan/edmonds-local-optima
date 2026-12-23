module
public import Intervals

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {P Q : Finset V} {C D : Edges V} {pot : V → ℚ} {zt : Finset V → ℚ}

theorem deepSpan (g : Landscape G M F L X x y pot zt h)
    (p : P ∈ deepCuts L M X h) (q : Q ∈ deepCuts L M X h) (s : P ⊂ Q)
    (e : adj G a b) (u : a ∈ P) (v : b ∈ X \ Q) :
    (∑ T ∈ between (deepCuts L M X h) P Q, zt T) ≤ 2*h := by
  have i := g.2.1
  have l := g.2.2.2.2.1
  have d := g.2.2.2.2.2.1
  obtain ⟨_,ps,_,_,_,_,⟨_,t,rt,lt⟩,_⟩ := deepInfo g p
  obtain ⟨_,qs,_,_,_,_,_,⟨_,r,rr,lr⟩,_⟩ := deepInfo g q
  have au := ps u
  have bv := (mem_sdiff.mp v).1
  have a' := lt _ au
  have b' := lr _ bv
  unfold adjusted at a' b'
  have vv : b ∈ X \ P := mem_sdiff.mpr ⟨bv,fun k => (mem_sdiff.mp v).2 (s.1 k)⟩
  have uu : a ∈ X \ (X \ Q) := mem_sdiff.mpr ⟨au,fun k => (mem_sdiff.mp k).2 (s.1 u)⟩
  rw [← (cropLoad d rt u vv e.1).1] at a'
  rw [← (cropLoad d rr v uu e.1.symm).1,pair_comm b a] at b'
  let I := between (deepCuts L M X h) P Q
  have inside : I ⊆ L := fun _ j => (deepInfo g (mem_filter.mp j).1).1
  have le : loadCut (branchCuts L X P) zt {a,b} +
      loadCut (branchCuts L X (X \ Q)) zt {a,b} + (∑ T ∈ I, zt T) ≤ loadCut L zt {a,b} := by
    have rwI : (∑ T ∈ I, zt T) = ∑ T ∈ L, if T ∈ I then zt T else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr inside]
    rw [rwI,loadCut,loadCut,loadCut,branchCuts,branchCuts,sum_filter,sum_filter,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro T w
    have non := (d.1 T w).2.2
    have sub := (d.1 T w).1
    have no : ¬(Internal X P T ∧ Internal X (X \ Q) T) := by
      obtain ⟨z,k,r⟩ := not_subset.mp s.2
      have sep : Disjoint P (X \ Q) := disjoint_sdiff.mono_left s.1
      have o : z ∈ X \ (P ∪ (X \ Q)) := mem_sdiff.mpr ⟨qs k,by simp [r,k]⟩
      exact fun b => disjoint_left.mp (branchDisjoint l i d sep o) (mem_filter.mpr ⟨w,b.1⟩)
        (mem_filter.mpr ⟨w,b.2⟩)
    by_cases m : T ∈ I
    · obtain ⟨_,pt,tq⟩ := mem_filter.mp m
      have n1 : ¬Internal X P T := fun k => k.elim pt.2
        (fun c => (mem_sdiff.mp vv).2 (c (mem_sdiff.mpr ⟨bv,fun z => (mem_sdiff.mp v).2 (tq.1 z)⟩)))
      have n2 : ¬Internal X (X \ Q) T := by
        rintro (k|k)
        · exact (mem_sdiff.mp (k (pt.1 u))).2 (s.1 u)
        exact tq.2 fun _ j => by_contra (fun n => (mem_sdiff.mp (k (mem_sdiff.mpr ⟨qs j,n⟩))).2 j)
      have c := (pairCross (S := T) e.1).mpr
        (.inl ⟨pt.1 u,fun z => (mem_sdiff.mp v).2 (tq.1 z)⟩)
      simp [m,n1,n2,c]
    by_cases k : Internal X P T <;> by_cases z : Internal X (X \ Q) T <;>
      by_cases c : crosses T {a,b} <;> simp [k,z,m,c,non]; exact (no ⟨k,z⟩).elim
  have r := dualEdge d e
  change (∑ T ∈ I, zt T) ≤ 2*h
  linarith [(d.2 _ e.2).1]

end C3
