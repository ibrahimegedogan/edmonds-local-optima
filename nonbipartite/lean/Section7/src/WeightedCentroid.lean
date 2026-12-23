module
public import Contraction

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Separator

open SimpleGraph
variable {J V : Type} {T : SimpleGraph J} {G : SimpleGraph V} {z d a b : J}

def side (T : SimpleGraph J) (z d t : J) := (T.deleteEdges {s(z,d)}).Reachable d t

theorem away (tree : T.IsTree) (e : T.Adj z d) : ¬ side T z d z :=
  fun r => (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic e)) r.symm

theorem crossing (e : T.Adj a b) (h : ¬ side T z d a) (q : side T z d b) :
    a = z ∧ b = d := by
  by_cases w : s(a,b) = s(z,d)
  · rcases Sym2.eq_iff.mp w with l|l
    · exact l
    exact (h (l.1.symm ▸ (show side T z d d from .rfl))).elim
  have t : (T.deleteEdges {s(z,d)}).Adj a b := deleteEdges_adj.mpr ⟨e,w⟩
  exact (h (q.trans t.symm.reachable)).elim

def directions (T : SimpleGraph J) (z a : J) := {d | T.Adj z d ∧ side T z d a}

theorem sameDirection (e : T.Adj a b) (l : a ≠ z) (r : b ≠ z) :
    directions T z a = directions T z b := by
  ext d
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · exact of_not_not fun n => r (crossing e.symm n h.2).1
  exact of_not_not fun n => l (crossing e n h.2).1

theorem hasDirection (tree : T.IsTree) (ne : a ≠ z) : (directions T z a).Nonempty := by
  obtain ⟨p⟩ := tree.connected a z
  induction p with
  | nil => contradiction
  | @cons a b z e _ ih =>
    by_cases h : b = z
    · subst b; exact ⟨a,e.symm,.rfl⟩
    rw [sameDirection e ne h]
    exact ih h

theorem shorter (p : T.Walk a b) (h : ¬ side T z d a) (q : side T z d b) :
    T.dist b d + 1 ≤ p.length := by
  induction p with
  | nil => contradiction
  | @cons a u b e w ih =>
    rw [Walk.length_cons]
    by_cases s : side T z d u
    · rw [← (crossing e h s).2,dist_comm]
      exact Nat.succ_le_succ (dist_le w)
    exact Nat.le_succ_of_le (ih s q)

/-- Repeated images under home encode the weights. The tree itself may be infinite. -/
theorem centroid (tree : T.IsTree) (W : Finset V) (home : V → J) :
    ∃ z, ∀ d, T.Adj z d → 2*(W.filter (fun v => side T z d (home v))).card ≤ W.card := by
  let cost := fun z => ∑ v ∈ W, T.dist (home v) z
  obtain ⟨r⟩ := tree.connected.nonempty
  have ex : ∃ n, ∃ z, cost z = n := ⟨_,r,rfl⟩
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  refine ⟨z,fun d e => ?_⟩
  have best : cost z ≤ cost d := hz ▸ Nat.find_min' ex (show ∃ i, cost i = cost d from ⟨_,rfl⟩)
  let f (v : V) := side T z d (home v)
  have each (v) : T.dist (home v) d + (if f v then 2 else 0) ≤ T.dist (home v) z + 1 := by
    split
    next s =>
      obtain ⟨p,h⟩ := tree.connected.exists_walk_length_eq_dist z (home v)
      rw [dist_comm (u := home v) (v := z),← h]
      have := shorter p (away tree e) s
      omega
    next =>
      have := tree.dist_eq_dist_add_one_of_adj (home v) e
      omega
  have sum := sum_le_sum (s := W) (fun v _ => each v)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at sum
  change cost d + (W.filter f).card * 2 ≤ cost z + W.card at sum
  change 2 * (W.filter f).card ≤ W.card
  omega

/-- The color of a vertex outside the chosen bag is constant on every
    edge missing the bag. Every color class has at most half the weight. -/
theorem bagSeparator {B : J → Finset V} {cap : ℕ} (q : TreeBags G Set.univ T B cap)
    (W : Finset V) :
    ∃ z : J, ∃ color : V → Set J,
      (∀ v u, v ∉ B z → u ∉ B z → G.Adj v u → color v = color u) ∧
      ∀ v ∈ W \ B z, 2*((W \ B z).filter (fun u => color u = color v)).card ≤ W.card := by
  have run (v : V) := branchConnected.mpr (q.running v (Set.mem_univ _))
  choose home mem using fun v => (run v).1
  obtain ⟨z,bound⟩ := centroid q.tree W home
  let color := fun v => directions T z (home v)
  have fixed (v) (f : v ∉ B z) (j) (h : v ∈ B j) : color v = directions T z j := by
    let P (i : J) := directions T z (home v) = directions T z i
    have flat : ∀ i ∈ {t | v ∈ B t}, ∀ l ∈ {t | v ∈ B t}, T.Adj i l → (P i ↔ P l) := by
      intro i hi l hl e
      unfold P
      rw [sameDirection (z := z) e (fun e => f (e ▸ hi)) (fun e => f (e ▸ hl))]
    exact ((run v).2 P flat _ (mem v) _ h).mp rfl
  refine ⟨z,color,?_,?_⟩
  · intro v u f g e
    obtain ⟨j,l,r⟩ := q.edges v (Set.mem_univ _) u (Set.mem_univ _) e
    exact (fixed v f j l).trans (fixed u g j r).symm
  intro v hv
  have ne : home v ≠ z := fun e => (mem_sdiff.mp hv).2 (e ▸ mem v)
  obtain ⟨d,l,r⟩ := hasDirection q.tree ne
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (bound d l)
  intro u hu
  obtain ⟨h,eq⟩ := mem_filter.mp hu
  have hd : d ∈ color u := eq.symm ▸ (show d ∈ color v from ⟨l,r⟩)
  exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,hd.2⟩

variable {m : ℕ}

/-- Pick whole color classes, using the largest union of size at most m. -/
theorem grouping {U : Finset V} {α : Type} (color : V → α)
    (big : m < U.card)
    (bound : ∀ v ∈ U, (U.filter (fun u => color u = color v)).card ≤ m) :
    ∃ P ⊆ U, m ≤ 2*P.card ∧ P.card ≤ m ∧
      ∀ a ∈ P, ∀ b ∈ U \ P, color a ≠ color b := by
  let closed (P : Finset V) := ∀ a ∈ P, ∀ b ∈ U, color a = color b → b ∈ P
  let cand := U.powerset.filter (fun P => P.card ≤ m ∧ closed P)
  obtain ⟨P,h,best⟩ := exists_max_image cand card
    (show cand.Nonempty from ⟨∅,by simp [cand,closed]⟩)
  obtain ⟨l,b,c⟩ := mem_filter.mp h
  have sub := mem_powerset.mp l
  refine ⟨P,sub,?_,b,fun a ha v hv eq =>
    (mem_sdiff.mp hv).2 (c a ha v (mem_sdiff.mp hv).1 eq)⟩
  by_contra! small
  obtain ⟨v,hv,np⟩ := not_subset.mp (show ¬ U ⊆ P from fun u => by have := card_le_card u; omega)
  let D := U.filter (fun i => color i = color v)
  have d : closed D := fun a ha i hi eq => mem_filter.mpr ⟨hi,eq.symm.trans (mem_filter.mp ha).2⟩
  have e : D ⊆ U := filter_subset _ _
  have sz := best D (mem_filter.mpr ⟨mem_powerset.mpr e,bound v hv,d⟩)
  have cc : closed (P ∪ D) := by
    intro a ha i hi eq
    rcases mem_union.mp ha with p|t
    · exact mem_union_left _ (c a p i hi eq)
    exact mem_union_right _ (d a t i hi eq)
  have t := best (P ∪ D) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub e),
    (card_union_le _ _).trans (by omega),cc⟩)
  have eq := eq_of_subset_of_card_le (show P ⊆ P ∪ D from subset_union_left) t
  exact np (eq.symm ▸ mem_union_right P (show v ∈ D from mem_filter.mpr ⟨hv,rfl⟩))

theorem splitLabels {L R Z P : Finset V} (dj : Disjoint L R)
    (l : L.card = m) (r : R.card = m) (small : 4*Z.card < m)
    (sub : P ⊆ (L ∪ R) \ Z) (low : m ≤ 2*P.card) (high : P.card ≤ m) :
    let Q := ((L ∪ R) \ Z) \ P
    (Z.card < (P ∩ L).card ∧ Z.card < (Q ∩ R).card) ∨
    (Z.card < (P ∩ R).card ∧ Z.card < (Q ∩ L).card) := by
  intro Q
  have sum : (P ∩ L).card + (P ∩ R).card = P.card := by
    rw [← card_union_of_disjoint (dj.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left,inter_eq_left.mpr (sub.trans sdiff_subset)]
  have cover (A : Finset V) (ha : A ⊆ L ∪ R) :
      A.card ≤ (P ∩ A).card + (Q ∩ A).card + Z.card := by
    have e : A ⊆ P ∩ A ∪ Q ∩ A ∪ Z := by
      intro i hi
      have := ha hi
      simp only [Q,mem_union,mem_inter,mem_sdiff] at *
      tauto
    exact (card_le_card e).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))
  have := cover L subset_union_left
  have := cover R subset_union_right
  omega

end Blossom.Separator
