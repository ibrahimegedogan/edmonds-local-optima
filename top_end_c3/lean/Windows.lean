module
public import DeepSpan

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {P Q : Finset V} {C D : Edges V} {pot : V → ℚ} {zt : Finset V → ℚ}

theorem leftWindow (g : Landscape G M F L X x y pot zt h) {U : Finset V} :
    ∃ P, (P = ∅ ∨ (P ∈ deepCuts L M X h ∧ P ⊂ U ∧
      2*h < ∑ T ∈ between (deepCuts L M X h) P U, zt T)) ∧
      (∑ T ∈ between (deepCuts L M X h) P U, zt T) ≤ 2*h + (h : ℚ)/2 := by
  let D := deepCuts L M X h
  let R := D.filter fun A => A ⊂ U ∧ 2*h < ∑ T ∈ between D A U, zt T
  have ex : ∃ P, (P = ∅ ∨ P ∈ R) ∧ ∀ T ∈ between D P U, T ∉ R := by
    by_cases ne : R.Nonempty
    · obtain ⟨P,p,r⟩ := exists_max_image R card ne
      exact ⟨_,.inr p,fun T t k => (card_lt_card (mem_filter.mp t).2.1).not_ge (r T k)⟩
    exact ⟨∅,.inl rfl,fun T _ k => ne ⟨T,k⟩⟩
  obtain ⟨P,p,r⟩ := ex
  refine ⟨P,p.imp_right (fun j => mem_filter.mp j),?_⟩
  let I := between D P U
  by_cases ne : I.Nonempty
  case neg =>
    change (∑ T ∈ I, zt T) ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity
  obtain ⟨A,i,b⟩ := exists_min_image I card ne
  obtain ⟨a,s,t⟩ := mem_filter.mp i
  have ub : (∑ T ∈ between D A U, zt T) ≤ 2*h :=
    le_of_not_gt fun bad => r A i (mem_filter.mpr ⟨a,t,bad⟩)
  have sub : I.erase A ⊆ between D A U := by
    intro T j
    obtain ⟨n,k⟩ := mem_erase.mp j
    obtain ⟨v,z,w⟩ := mem_filter.mp k
    have l : A ⊂ T := by
      have no : ¬ T ⊆ A := fun d => n (eq_of_subset_of_card_le d (b T k))
      exact ⟨(orderedDeep g a v).resolve_right no,no⟩
    exact mem_filter.mpr ⟨v,l,w⟩
  have d := g.2.2.2.2.2.1
  have q := (sum_le_sum_of_subset_of_nonneg sub (f := zt)
    (fun T k _ => (d.1 T (deepInfo g (mem_filter.mp k).1).1).2.2)).trans ub
  have z := (deepInfo g a).2.2.2.2.2.2.2.2
  change (∑ T ∈ I, zt T) ≤ _
  rw [← add_sum_erase _ zt i]
  linarith

theorem rightWindow (g : Landscape G M F L X x y pot zt h) {U : Finset V} :
    ∃ Q, (Q = X ∨ (Q ∈ deepCuts L M X h ∧ U ⊂ Q ∧
      2*h < ∑ T ∈ between (deepCuts L M X h) U Q, zt T)) ∧
      (∑ T ∈ between (deepCuts L M X h) U Q, zt T) ≤ 2*h + (h : ℚ)/2 := by
  let D := deepCuts L M X h
  let R := D.filter fun A => U ⊂ A ∧ 2*h < ∑ T ∈ between D U A, zt T
  have ex : ∃ Q, (Q = X ∨ Q ∈ R) ∧ ∀ T ∈ between D U Q, T ∉ R := by
    by_cases ne : R.Nonempty
    · obtain ⟨Q,p,r⟩ := exists_min_image R card ne
      exact ⟨_,.inr p,fun T t k => (card_lt_card (mem_filter.mp t).2.2).not_ge (r T k)⟩
    exact ⟨X,.inl rfl,fun T _ k => ne ⟨T,k⟩⟩
  obtain ⟨Q,p,r⟩ := ex
  refine ⟨Q,p.imp_right (fun j => mem_filter.mp j),?_⟩
  let I := between D U Q
  by_cases ne : I.Nonempty
  case neg =>
    change (∑ T ∈ I, zt T) ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity
  obtain ⟨A,i,b⟩ := exists_max_image I card ne
  obtain ⟨a,s,t⟩ := mem_filter.mp i
  have ub : (∑ T ∈ between D U A, zt T) ≤ 2*h :=
    le_of_not_gt fun bad => r A i (mem_filter.mpr ⟨a,s,bad⟩)
  have sub : I.erase A ⊆ between D U A := by
    intro T j
    obtain ⟨n,k⟩ := mem_erase.mp j
    obtain ⟨v,z,w⟩ := mem_filter.mp k
    have l : T ⊂ A := by
      have no : ¬ A ⊆ T := fun d => Ne.symm n (eq_of_subset_of_card_le d (b T k))
      exact ⟨(orderedDeep g v a).resolve_right no,no⟩
    exact mem_filter.mpr ⟨v,z,l⟩
  have d := g.2.2.2.2.2.1
  have q := (sum_le_sum_of_subset_of_nonneg sub (f := zt)
    (fun T k _ => (d.1 T (deepInfo g (mem_filter.mp k).1).1).2.2)).trans ub
  have z := (deepInfo g a).2.2.2.2.2.2.2.2
  change (∑ T ∈ I, zt T) ≤ _
  rw [← add_sum_erase _ zt i]
  linarith

theorem massWindow (g : Landscape G M F L X x y pot zt h) (u : U ∈ deepCuts L M X h)
    (b : (∑ T ∈ between (deepCuts L M X h) P U, zt T) ≤ 2*h + (h : ℚ)/2)
    (c : (∑ T ∈ between (deepCuts L M X h) U Q, zt T) ≤ 2*h + (h : ℚ)/2) :
    (∑ T ∈ between (deepCuts L M X h) P Q, zt T) ≤ 6*h := by
  let D := deepCuts L M X h
  let A := between D P U
  let B := between D U Q
  have sub : between D P Q ⊆ insert U (A ∪ B) := by
    intro T t
    obtain ⟨v,z,w⟩ := mem_filter.mp t
    by_cases e : T = U
    · exact mem_insert.mpr (.inl e)
    apply mem_insert_of_mem
    rcases orderedDeep g v u with s|s
    · exact mem_union_left _ (mem_filter.mpr ⟨v,z,Finset.ssubset_iff_subset_ne.mpr ⟨s,e⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨v,Finset.ssubset_iff_subset_ne.mpr ⟨s,Ne.symm e⟩,w⟩)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro T i j
    exact (mem_filter.mp i).2.2.2 (mem_filter.mp j).2.1.1
  have no : U ∉ A ∪ B := by simp [A,B,between]
  have incl : insert U (A ∪ B) ⊆ D := insert_subset u (union_subset (filter_subset _ _) (filter_subset _ _))
  have le := sum_le_sum_of_subset_of_nonneg sub (f := zt) (fun T k _ =>
    (g.2.2.2.2.2.1.1 _ (deepInfo g (incl k)).1).2.2)
  rw [sum_insert no,sum_union dis] at le
  apply le.trans
  unfold A B D
  have z := (deepInfo g u).2.2.2.2.2.2.2.2
  linarith

end C3
