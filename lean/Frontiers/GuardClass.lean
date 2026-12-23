module
public import Cloning

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Guard

/-- Equal ranks can be removed in any order. The tests count even same-rank
    neighbors, so every refinement gives the asserted forward degree. -/
structure Order {A B : Type} (G : Graph A B) where
  l : A → ℕ
  r : B → ℕ
  left : ∀ u, ∃ S : Finset B, S.card ≤ 2 ∧ ∀ w, G u w → l u ≤ r w → w ∈ S
  right : ∀ w, ∃ S : Finset A, S.card ≤ 2 ∧ ∀ u, G u w → r w ≤ l u → u ∈ S

theorem Order.noK33 {A B : Type} {G : Graph A B} (o : Order G)
    (U : Finset A) (W : Finset B) (u : 3 ≤ U.card) (w : 3 ≤ W.card)
    (e : ∀ i ∈ U, ∀ j ∈ W, G i j) : False := by
  obtain ⟨i,hi,a⟩ := exists_min_image U o.l (card_pos.mp (by omega))
  obtain ⟨j,hj,b⟩ := exists_min_image W o.r (card_pos.mp (by omega))
  rcases le_total (o.l i) (o.r j) with l|r
  · obtain ⟨S,s,h⟩ := o.left i
    have := card_le_card (show W ⊆ S from fun v hv => h v (e i hi v hv) (l.trans (b _ hv)))
    omega
  obtain ⟨S,s,h⟩ := o.right j
  have := card_le_card (show U ⊆ S from fun v hv => h v (e v hv j hj) (r.trans (a _ hv)))
  omega

namespace Formula
variable {f : Formula} {t : ℕ}
def rankL (b : f.X → Bool) : f.L t → ℕ
  | .tip _ => 0
  | .gamma _ => 2
  | .g => 4
  | .p => 6
  | .s _ => 8
  | .main (.pad _) => 7
  | .main (.truth (i,c)) => if c = b i then 10 else 12
  | .x => 13
  | .main (.clause _) => 15
  | .big => 16
def rankR : f.R t → ℕ
  | .tail _ => 1
  | .alpha _ => 3
  | .q => 5
  | .y => 16
  | .main .hub => 9
  | .a _ => 11
  | .main (.lit _) => 14
  | .main _ => 7

def elimination (h : f.Bounded) (t : ℕ) : Order (f.graph t) := by
  let b := fun i => (h i).choose
  refine ⟨rankL b,rankR,?_,?_⟩
  · intro u
    cases u with
    | tip i =>
      refine ⟨{.tail i},by simp,?_⟩
      intro w e l; cases w <;> simp [graph] at e
      exact mem_singleton.mpr (congrArg _ e.symm)
    | gamma k =>
      refine ⟨{.alpha k,.main k.2.1},card_le_two,?_⟩
      intro w e l; cases w <;> simp [graph] at e <;> simp [e]
    | g =>
      refine ⟨{.q},by simp,?_⟩
      intro w e l; cases w <;> simp [graph,rankL,rankR] at e l ⊢
    | p =>
      refine ⟨{.y,.main .hub},card_le_two,?_⟩
      intro w e l; cases w <;> simp [graph] at e ⊢
      rename_i z'
      cases z' <;> simp at e ⊢
    | s i =>
      refine ⟨{.a i,.main .hub},card_le_two,?_⟩
      intro w e l; cases w <;> simp [graph,rankL,rankR] at e l ⊢
      · exact e.symm
      rename_i z'
      cases z' <;> simp at e l ⊢
    | x =>
      refine ⟨∅,by simp,?_⟩
      intro w e l; cases w <;> simp [graph,rankL,rankR] at e l
    | big =>
      refine ⟨∅,by simp,?_⟩
      intro w e l; cases w <;> simp [graph,rankL,rankR] at e l
      rename_i z'
      cases z' <;> simp at l
    | main u =>
      rcases u with ⟨⟨i,c⟩⟩|j|a
      · let S := (f.conflicts i c).image (fun o => R.main (t := t) (.lit o))
        have l : S.card ≤ (f.conflicts i c).card := card_image_le
        have m (o) (e : f.var o = i ∧ f.bad o = c) : R.main (.lit o) ∈ S :=
          mem_image.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
        by_cases q : c = b i
        · have z := (h i).choose_spec.1
          change (f.conflicts i (b i)).card ≤ 1 at z
          rw [← q] at z
          refine ⟨insert (.a i) S,(card_insert_le _ _).trans (by omega),?_⟩
          intro w e lt
          cases w <;> simp [graph,rankL,rankR,q] at e lt
          · subst_vars; simp_all only [mem_insert,true_or]
          rename_i z'
          cases z' <;> simp [direct] at e
          exact mem_insert_of_mem (m _ (by rw [q]; exact e))
        have u : c = !(b i) := by cases c <;> cases a : b i <;> simp_all
        have z := (h i).choose_spec.2
        change (f.conflicts i (!(b i))).card ≤ 2 at z
        rw [← u] at z
        refine ⟨S,l.trans z,?_⟩
        intro w e lt
        cases w <;> simp [graph,rankL,rankR,q] at e lt
        rename_i z'
        cases z' <;> simp [direct] at e
        exact m _ e
      · refine ⟨{.y},by simp,?_⟩
        intro w e l; cases w <;> simp [graph,rankL,rankR] at e l ⊢
        rename_i z'
        cases z' <;> simp at l
      · refine ⟨∅,by simp,?_⟩
        intro w e l; cases w <;> simp [graph,direct,rankL,rankR] at e l
  · intro w
    cases w with
    | q =>
      refine ⟨{.x,.big},card_le_two,?_⟩
      intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢
    | y =>
      refine ⟨∅,by simp,?_⟩
      intro u e l; cases u <;> simp [graph,rankL,rankR] at e l
      rename_i v
      cases v <;> simp at e l
    | a i =>
      refine ⟨{.x,.main (.truth (i,!(b i)))},card_le_two,?_⟩
      intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢
      rename_i v
      rcases v with ⟨⟨j,c⟩⟩|j|j <;> simp at e l ⊢
      subst j
      cases c <;> cases q : b i <;> simp_all
    | tail i =>
      refine ⟨{.x},by simp,?_⟩
      intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢
    | alpha k =>
      refine ⟨{.g,.main k.1},card_le_two,?_⟩
      intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢

      exact e.symm
    | main z' =>
      cases z' with
      | lit o =>
        refine ⟨{.big,.main (.clause (f.cl o))},card_le_two,?_⟩
        intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢
        rename_i v
        rcases v with ⟨⟨i,c⟩⟩|j|j <;> simp [direct] at e l ⊢
        · split at l <;> omega
        exact e.symm
      | aux i =>
        refine ⟨{.big,.s i},card_le_two,?_⟩
        intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢
        · exact e
        rename_i v
        rcases v with ⟨⟨i,c⟩⟩|j|j <;> simp [direct] at e
      | pad _ | z | hub =>
        refine ⟨{.big},by simp,?_⟩
        intro u e l; cases u <;> simp [graph,rankL,rankR] at e l ⊢
        rename_i v
        rcases v with ⟨⟨i,c⟩⟩|j|j <;> simp [direct] at e

theorem connected (f : Formula) (t : ℕ) : Connected (f.graph t) := by
  have pos : 0 < Fintype.card (f.L t) := Fintype.card_pos_iff.mpr ⟨.x⟩
  refine ⟨by omega,?_⟩
  intro A B e
  have main (w : f.Z) : R.main w ∈ B ↔ R.q ∈ B :=
    (e .big (.main w) trivial).symm.trans (e .big .q trivial)
  have all (v : f.R t) : v ∈ B ↔ R.q ∈ B := by
    cases v with
    | q => rfl
    | y => exact (e .p .y trivial).symm.trans ((e .p (.main .hub) trivial).trans (main .hub))
    | a i => exact (e .x (.a i) trivial).symm.trans (e .x .q trivial)
    | tail i => exact (e .x (.tail i) trivial).symm.trans (e .x .q trivial)
    | main w => exact main w
    | alpha k => exact (e .g (.alpha k) trivial).symm.trans (e .g .q trivial)
  have left (u : f.L t) : u ∈ A ↔ R.q ∈ B := by
    suffices ∃ w, f.graph t u w by
      obtain ⟨w,g⟩ := this
      exact (e _ _ g).trans (all w)
    cases u with
    | x | g | big => exact ⟨.q,trivial⟩
    | p => exact ⟨.y,trivial⟩
    | s i => exact ⟨.a i,rfl⟩
    | main i => exact ⟨.alpha (i,.z,true),by cases i <;> rfl⟩
    | gamma k => exact ⟨.alpha k,rfl⟩
    | tip i => exact ⟨.tail i,rfl⟩
  by_cases q : R.q ∈ B
  · exact Or.inr ⟨eq_univ_of_forall fun u => (left u).mpr q,
      eq_univ_of_forall fun v => (all v).mpr q⟩
  exact Or.inl ⟨eq_empty_iff_forall_notMem.mpr fun u => mt (left u).mp q,
    eq_empty_iff_forall_notMem.mpr fun v => mt (all v).mp q⟩

end Formula
end Guard
end Matching
