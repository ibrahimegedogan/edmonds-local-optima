module
public import WeightedCentroid
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Separator

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {M N : Reln V} {I : Set V}
variable {L R A B Z : Finset V}

/-- All internal vertices are required. Every terminal outside A and B stays free. -/
def accepts (G : SimpleGraph V) (I : Set V) (A B : Finset V) :=
  ∃ M, PM G (I ∪ ↑A ∪ ↑B) M

structure Balanced (G : SimpleGraph V) (I : Set V) (L R : Finset V) : Prop where
  apart : Disjoint L R
  exterior : ∀ v ∈ L ∪ R, v ∉ I
  exactCount : ∀ A ⊆ L, ∀ B ⊆ R, accepts G I A B ↔ A.card = B.card

def overlay (u : Valid G M) (v : Valid G N) : SimpleGraph V where
  Adj i j := M i j ∨ N i j
  symm := ⟨fun _ _ e => e.imp (fun l => u.sym l) (fun r => v.sym r)⟩
  loopless := ⟨fun _ e => e.elim (fun l => (u.edge l).ne rfl) (fun r => (v.edge r).ne rfl)⟩

theorem baseMatching (s : Balanced G I L R) : ∃ M, PM G I M := by
  have h := (s.exactCount ∅ (empty_subset _) ∅ (empty_subset _)).mpr rfl
  simpa [accepts] using h

/-- Switch just one connected component, including any shared matching edges in it. -/
theorem localBalance (s : Balanced G I L R) (a : A ⊆ L) (b : B ⊆ R)
    (u : PM G I M) (v : PM G (I ∪ ↑A ∪ ↑B) N)
    (D : (overlay u.toValid v.toValid).ConnectedComponent) :
    (A.filter (· ∈ D.supp)).card = (B.filter (· ∈ D.supp)).card := by
  have m := u.piece (T := D.suppᶜ) (fun _ _ e l r =>
    l ((D.mem_supp_congr_adj (show (overlay u.toValid v.toValid).Adj _ _ from Or.inl e)).mpr r))
  have n := v.piece (T := D.supp) (fun _ _ e l =>
    D.mem_supp_of_adj_mem_supp l (Or.inr e))
  apply (s.exactCount _ ((filter_subset _ _).trans a) _ ((filter_subset _ _).trans b)).mp
  have t := m.combine n (Set.disjoint_left.mpr fun _ i j => i.2 j.2)
  refine ⟨join (restrict M D.suppᶜ) (restrict N D.supp),?_⟩
  convert t using 1
  ext
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,mem_coe,mem_filter]
  tauto

theorem leaves [Fintype V] [DecidableRel G.Adj] (c : G.Connected)
    (bound : ∀ i, G.degree i ≤ 2) :
    (univ.filter (fun i => G.degree i ≤ 1)).card ≤ 2 := by
  have t := c.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at t
  have q := sum_le_sum (s := univ) (fun i _ =>
    (show G.degree i + (if G.degree i ≤ 1 then 1 else 0) ≤ 2 by
      have := bound i
      split <;> omega))
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,← sum_filter] at q
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at q
  omega

def mate (M : Reln V) (i : V) := if h : i ∈ supp M then Classical.choose h else i

theorem paired {i j : V} (u : Valid G M) (h : M i j) : mate M i = j := by
  have t : i ∈ supp M := ⟨_,h⟩
  rw [mate,dite_eq_left t]
  exact u.uniq (Classical.choose_spec t) h

variable [Fintype V]

theorem componentEnds (u : PM G I M) (v : Valid G N)
    (D : (overlay u.toValid v).ConnectedComponent) {a b c : V}
    (ha : a ∈ D.supp) (hb : b ∈ D.supp) (hc : c ∈ D.supp)
    (la : a ∉ I) (lb : b ∉ I) (lc : c ∉ I) (ac : a ≠ c) (bc : b ≠ c) : a = b := by
  let H := D.toSimpleGraph
  have sz (i : D.supp) (W : Finset V) (h : ∀ j, H.Adj i j → j.val ∈ W) :
      H.degree i ≤ W.card := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn Subtype.val
      (fun j t => h j ((H.mem_neighborFinset i j).mp t)) Subtype.val_injective.injOn
  have bound (i : D.supp) : H.degree i ≤ 2 := by
    apply le_trans (sz i {mate M i,mate N i} ?_) card_le_two
    rintro j (e|e)
    · exact mem_insert.mpr (Or.inl (paired u.toValid e).symm)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (paired v e).symm))
  let F := univ.filter (fun i : D.supp => H.degree i ≤ 1)
  have terminal (i : D.supp) (l : i.val ∉ I) : i ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,(sz i {mate N i} ?_).trans (card_singleton _).le⟩
    rintro j (e|e)
    · exact (l (u.ends e).1).elim
    exact mem_singleton.mpr (paired v e).symm
  have t : F.card ≤ 2 := leaves D.connected_toSimpleGraph bound
  by_contra ab
  have sub : ({a,b,c} : Finset V) ⊆ F.image Subtype.val := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact mem_image.mpr ⟨⟨_,ha⟩,terminal _ la,rfl⟩
    · exact mem_image.mpr ⟨⟨_,hb⟩,terminal _ lb,rfl⟩
    exact mem_image.mpr ⟨⟨_,hc⟩,terminal _ lc,rfl⟩
  have := (card_le_card sub).trans (card_image_le.trans t)
  simp [ab,ac,bc] at this

/-- Each selected left terminal lies in its own connected component of the
    two matchings, together with a selected right terminal. -/
theorem linked (s : Balanced G I L R) (a : A ⊆ L) (b : B ⊆ R) (eq : A.card = B.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ i ∈ A, ∃ j ∈ B, H.Reachable i j) ∧
      ∀ i ∈ A, ∀ j ∈ A, H.Reachable i j → i = j := by
  obtain ⟨M,u⟩ := baseMatching s
  obtain ⟨N,v⟩ := (s.exactCount _ a _ b).mpr eq
  let H := overlay u.toValid v.toValid
  have reach (i) (hi : i ∈ A) : ∃ j ∈ B, H.Reachable i j := by
    let D := H.connectedComponentMk i
    have t : 0 < (A.filter (· ∈ D.supp)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    rw [localBalance s a b u v D] at t
    obtain ⟨j,hj⟩ := card_pos.mp t
    obtain ⟨l,r⟩ := mem_filter.mp hj
    exact ⟨j,l,ConnectedComponent.eq.mp ((D.mem_supp_iff j).mp r).symm⟩
  refine ⟨H,fun _ _ e => e.elim (fun t => u.edge t) (fun t => v.edge t),reach,?_⟩
  intro i hi j hj r
  obtain ⟨c,hc,t⟩ := reach i hi
  let D := H.connectedComponentMk i
  have ne (z) (hz : z ∈ A) : z ≠ c := fun e => disjoint_left.mp s.apart (e ▸ a hz) (b hc)
  exact componentEnds u v.toValid D rfl (ConnectedComponent.eq.mpr r.symm)
    (ConnectedComponent.eq.mpr t.symm)
    (s.exterior _ (mem_union_left _ (a hi))) (s.exterior _ (mem_union_left _ (a hj)))
    (s.exterior _ (mem_union_right _ (b hc))) (ne i hi) (ne j hj)

theorem capacity {α : Type} (s : Balanced G I L R) (a : A ⊆ L) (b : B ⊆ R)
    (eq : A.card = B.card) (color : V → α)
    (flat : ∀ i j, i ∉ Z → j ∉ Z → G.Adj i j → color i = color j)
    (diff : ∀ i ∈ A, ∀ j ∈ B, color i ≠ color j) : A.card ≤ Z.card := by
  obtain ⟨H,le,reach,inj⟩ := linked s a b eq
  have hit (i : A) : ∃ z ∈ Z, H.Reachable i.val z := by
    obtain ⟨j,hj,r⟩ := reach i.val i.property
    by_contra! miss
    have same {v} (t : H.Reachable i.val v) : color i.val = color v := by
      obtain ⟨p⟩ := t
      have aux {u v} (p : H.Walk u v) (l : H.Reachable i.val u) : color u = color v := by
        induction p with
        | nil => rfl
        | @cons u w v e _ ih =>
          have t := l.trans e.reachable
          exact (flat _ _ (fun h => miss _ h l) (fun h => miss _ h t) (le e)).trans (ih t)
      exact aux p .rfl
    exact diff _ i.property j hj (same r)
  choose f z t using hit
  have j : Function.Injective (fun i : A => (⟨f i,z i⟩ : Z)) := by
    intro i u e
    have same : f i = f u := congrArg Subtype.val e
    exact Subtype.ext (inj _ i.property _ u.property ((t i).trans (same ▸ (t u).symm)))
  simpa using Fintype.card_le_of_injective _ j

theorem widthBound {J : Type} {T : SimpleGraph J} {Bags : J → Finset V} {w m : ℕ}
    (s : Balanced G I L R) (l : L.card = m) (r : R.card = m)
    (q : TreeBags G Set.univ T Bags (w+1)) : m ≤ 4*(w+1) := by
  by_contra! fail
  obtain ⟨z,c,flat,bound⟩ := bagSeparator q (L ∪ R)
  let Z := Bags z
  let U := (L ∪ R) \ Z
  have sz : (L ∪ R).card = 2*m := by rw [card_union_of_disjoint s.apart,l,r,two_mul]
  have small : 4*Z.card < m := by have : Z.card ≤ w+1 := q.size z; omega
  have big : m < U.card := by
    have := card_sdiff_add_card_inter (L ∪ R) Z
    have t : ((L ∪ R) ∩ Z).card ≤ Z.card := card_le_card inter_subset_right
    unfold U
    omega
  obtain ⟨P,sub,lo,hi,sep⟩ := grouping c big (fun v hv =>
    Nat.le_of_mul_le_mul_left ((bound v hv).trans sz.le) (by decide))
  let Q := U \ P
  have cross {A B : Finset V} (a : Z.card < (A ∩ L).card) (b : Z.card < (B ∩ R).card)
      (diff : ∀ i ∈ A, ∀ j ∈ B, c i ≠ c j) : False := by
    obtain ⟨E,e,t⟩ := exists_subset_card_eq (show Z.card+1 ≤ (A ∩ L).card from a)
    obtain ⟨F,f,u⟩ := exists_subset_card_eq (show Z.card+1 ≤ (B ∩ R).card from b)
    have h : E.card ≤ Z.card := capacity s (e.trans inter_subset_right) (f.trans inter_subset_right)
      (t.trans u.symm) c flat (fun _ i _ j =>
        diff _ (mem_inter.mp (e i)).1 _ (mem_inter.mp (f j)).1)
    omega
  rcases splitLabels s.apart l r small sub lo hi with h|h
  · exact cross h.1 h.2 sep
  exact cross h.2 h.1 (fun i l j r => Ne.symm (sep j r i l))

/-- Least width over all tree decompositions, using bag capacity w+1. -/
def treewidth (G : SimpleGraph V) :=
  sInf {w : ℕ | ∃ (J : Type) (T : SimpleGraph J) (B : J → Finset V),
    TreeBags G Set.univ T B (w+1)}

theorem treewidthBound (s : Balanced G I L R) {m : ℕ} (l : L.card = m) (r : R.card = m) :
    m ≤ 4*(treewidth G+1) := by
  have trivialBag : TreeBags G Set.univ (⊥ : SimpleGraph Unit) (fun _ => univ)
      (Fintype.card V+1) := by
    refine ⟨IsTree.of_subsingleton,fun _ _ _ => Set.mem_univ _,?_,
      fun _ _ _ _ _ => ⟨(),mem_univ _,mem_univ _⟩,by simp⟩
    intro v _
    apply branchConnected.mp
    exact ⟨⟨(),mem_univ _⟩,fun _ _ _ _ _ _ => Iff.of_eq (congrArg _ (Subsingleton.elim _ _))⟩
  obtain ⟨_,_,_,h⟩ := Nat.sInf_mem (show {w : ℕ | ∃ (J : Type) (T : SimpleGraph J)
    (B : J → Finset V), TreeBags G Set.univ T B (w+1)}.Nonempty from
      ⟨_,Unit,_,_,trivialBag⟩)
  exact widthBound s l r h

end Blossom.Separator
