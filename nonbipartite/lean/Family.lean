module
public import Extendable
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section
noncomputable section
open Finset Classical
namespace Blossom

variable {V : Type} {G : SimpleGraph V} {x y : V} {M : Reln V} {r : ℕ} {T W : Finset V}

/-- A matching with r edges covers exactly 2r vertices. -/
def SizeMatching (G : SimpleGraph V) (r : ℕ) (M : Reln V) :=
  ∃ U : Finset V, U.card = 2*r ∧ PM G (↑U) M

def Extendable (G : SimpleGraph V) (r : ℕ) :=
  G.Connected ∧ (∃ M, SizeMatching G r M) ∧
  ∀ M, SizeMatching G r M → ∃ P, PM G Set.univ P ∧ ∀ ⦃a b⦄, M a b → P a b

theorem ofSubgraph {U : Set V} (q : ∃ H : G.Subgraph, H.verts = U ∧ H.IsMatching) :
    ∃ M, PM G U M := by
  obtain ⟨H,rfl,h⟩ := q
  refine ⟨H.Adj,⟨fun _ _ e => H.adj_sub e,fun _ _ e => H.adj_symm e,
    fun _ _ _ e f => h.eq_of_adj_left e f⟩,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨_,e⟩; exact H.edge_vert e
  exact fun t => (h t).exists

theorem pairSets {A B : Finset V} (dj : Disjoint A B) (sz : A.card = B.card)
    (adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : ∃ M, PM G (↑(A ∪ B : Finset V)) M := by
  rw [coe_union]
  exact ofSubgraph (SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (Finset.disjoint_coe.mpr dj) (Finset.equivOfCardEq sz)
    (fun i => adj _ i.property _ (Finset.equivOfCardEq sz i).property))

/-- T is independent. Both holes see precisely T, and the other vertices form a clique. -/
def family (T : Finset V) (x y : V) : SimpleGraph V where
  Adj a b := (a ∈ T ∧ b ∉ T) ∨ (b ∈ T ∧ a ∉ T) ∨
    (a ∉ T ∧ b ∉ T ∧ a ∈ except x y ∧ b ∈ except x y ∧ a ≠ b)
  symm := by constructor; intro a b; grind
  loopless := by constructor; intro a; grind

theorem independent {a b : V} (e : (family T x y).Adj a b) (t : a ∈ T) : b ∉ T :=
  e.elim And.right (fun u => (u.elim (fun h => h.2 t) (fun h => h.1 t)).elim)

theorem freeCount (size : T.card = r+2) (card : W.card = 2*r)
    (h : PM (family T x y) (↑W) M) : 2 ≤ (T \ W).card := by
  let mate (a : V) := if h : a ∈ supp M then Classical.choose h else a
  have paired {a} (ha : a ∈ W) : M a (mate a) := by
    have s := (h.covers a).mpr ha
    simp only [mate,dite_eq_left s]
    exact Classical.choose_spec s
  have bound : (W ∩ T).card ≤ (W \ T).card := by
    apply card_le_card_of_injOn mate
    · intro a ha
      obtain ⟨w,t⟩ := mem_inter.mp ha
      exact mem_sdiff.mpr ⟨(h.ends (paired w)).2,independent (h.edge (paired w)) t⟩
    intro a ha b hb eq
    have l := h.sym (paired (mem_inter.mp ha).1)
    rw [eq] at l
    exact h.uniq l (h.sym (paired (mem_inter.mp hb).1))
  have t := card_sdiff_add_card_inter T W
  rw [inter_comm T W] at t
  have := card_sdiff_add_card_inter W T
  omega

/-- Pair the remaining independent vertices with an equal-size set containing
    every uncovered end. What remains is an even clique. -/
theorem fill (hx : x ∉ T) (hy : y ∉ T) (even : Even W.card)
    (enough : 2 ≤ (W ∩ T).card) (room : 2*(W ∩ T).card ≤ W.card) :
    ∃ M, PM (family T x y) (↑W) M := by
  let X : Finset V := {x,y}
  have sub : W ∩ X ⊆ W \ T := by
    simp only [X,subset_iff,mem_inter,mem_insert,mem_singleton,mem_sdiff]
    grind
  have cap := card_inter_add_card_sdiff W T
  obtain ⟨B,ends,other,sz⟩ := exists_subsuperset_card_eq sub
    ((card_le_card inter_subset_right).trans (card_le_two.trans enough))
    (show (W ∩ T).card ≤ (W \ T).card by omega)
  have dj : Disjoint (W ∩ T) B := disjoint_left.mpr
    fun _ l r => (mem_sdiff.mp (other r)).2 (mem_inter.mp l).2
  obtain ⟨M,m⟩ := pairSets (G := family T x y) dj sz.symm
    (fun _ l _ r => Or.inl ⟨(mem_inter.mp l).2,(mem_sdiff.mp (other r)).2⟩)
  let U := W ∩ T ∪ B
  have le : U ⊆ W := union_subset inter_subset_left (other.trans sdiff_subset)
  have c : U.card = 2*(W ∩ T).card := by
    unfold U
    rw [card_union_of_disjoint dj,sz,two_mul]
  have el {i} (h : i ∈ W \ U) : i ∉ T ∧ i ∈ except x y := by
    obtain ⟨w,n⟩ := mem_sdiff.mp h
    have iX : i ∉ X := fun u => n (mem_union_right _ (ends (mem_inter.mpr ⟨w,u⟩)))
    simp only [X,mem_insert,mem_singleton,not_or] at iX
    exact ⟨fun t => n (mem_union_left _ (mem_inter.mpr ⟨w,t⟩)),iX⟩
  have clique : (family T x y).IsClique ↑(W \ U) := fun _ l _ r ne =>
    Or.inr (Or.inr ⟨(el l).1,(el r).1,(el l).2,(el r).2,ne⟩)
  have rem : Even (W \ U : Finset V).card := by
    obtain ⟨n,h⟩ := even
    rw [card_sdiff_of_subset le,c]
    exact ⟨n-(W ∩ T).card,by omega⟩
  obtain ⟨N,t⟩ := ofSubgraph ((clique.even_iff_exists_isMatching (Set.toFinite _)).mp
    (by rw [Set.ncard_coe_finset]; exact rem))
  have e : (↑U : Set V) ∪ ↑(W \ U) = ↑W := by
    rw [← coe_union,union_sdiff_of_subset le]
  rw [← e]
  exact ⟨_,m.combine t (Set.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i)⟩

variable [Fintype V]

theorem allExtend (hx : x ∉ T) (hy : y ∉ T) (size : T.card = r+2)
    (order : Fintype.card V = 4*r+4) (q : SizeMatching (family T x y) r M) :
    ∃ P, PM (family T x y) Set.univ P ∧ ∀ ⦃a b⦄, M a b → P a b := by
  obtain ⟨U,c,m⟩ := q
  let W := univ \ U
  have card : W.card = 2*r+4 := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _),card_univ,order,c]
    omega
  have eq : W ∩ T = T \ U := by ext; simp [W,and_comm]
  have room := card_le_card (show W ∩ T ⊆ T from inter_subset_right)
  obtain ⟨N,h⟩ := fill (W := W) hx hy ⟨r+2,by omega⟩
    (by rw [eq]; exact freeCount size c m) (by omega)
  have complete := m.combine h (Set.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i)
  have full : (↑U : Set V) ∪ ↑W = Set.univ := by ext; simp [W]
  rw [full] at complete
  exact ⟨_,complete,fun _ _ e => Or.inl e⟩

theorem familyExtendable (hx : x ∉ T) (hy : y ∉ T) (size : T.card = r+2)
    (order : Fintype.card V = 4*r+4) : Extendable (family T x y) r := by
  refine ⟨?_,?_,fun _ q => allExtend hx hy size order q⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
    refine ⟨x,fun v => ?_⟩
    by_cases h : v ∈ T
    · exact (show (family T x y).Adj x v from Or.inr (Or.inl ⟨h,hx⟩)).reachable
    exact (show (family T x y).Adj x t from Or.inr (Or.inl ⟨ht,hx⟩)).reachable.trans
      (show (family T x y).Adj t v from Or.inl ⟨ht,h⟩).reachable
  have lim : r ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,order,size]
    omega
  obtain ⟨B,b,s⟩ := exists_subset_card_eq lim
  obtain ⟨A,a,t⟩ := exists_subset_card_eq (show r ≤ T.card by omega)
  have dj : Disjoint A B := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (b j)).2 (a i)
  obtain ⟨M,m⟩ := pairSets (G := family T x y) dj (t.trans s.symm)
    (fun _ i _ j => Or.inl ⟨a i,(mem_sdiff.mp (b j)).2⟩)
  exact ⟨_,_,by rw [card_union_of_disjoint dj,s,t,two_mul],m⟩

theorem familyWitness (pos : 0 < r) (ne : x ≠ y) (hx : x ∉ T) (hy : y ∉ T)
    (size : T.card = r+2) (order : Fintype.card V = 4*r+4) :
    (∃ P, PM (family T x y) Set.univ P) ∧
    ∃ M, Near (family T x y) M x y ∧ ell (family T x y) M x y = 3 := by
  let G := family T x y
  let W := univ \ ({x,y} : Finset V)
  have card : W.card = 4*r+2 := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _),card_univ,order,card_pair ne]
    omega
  have sub : T ⊆ W := by
    intro i t
    simp only [W,mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  have wc : (W ∩ T).card = r+2 := by rw [inter_eq_right.mpr sub,size]
  obtain ⟨M,q⟩ := fill (W := W) hx hy ⟨2*r+1,by omega⟩ (by omega) (by omega)
  have eq : (↑W : Set V) = except x y := by ext; simp [W,except]
  rw [eq] at q
  have h : Near G M x y := ⟨ne,q⟩
  have left {a} (e : G.Adj x a) : a ∈ T := by
    rcases e with t|t|t
    · exact (hx t.1).elim
    · exact t.1
    exact (t.2.2.1.1 rfl).elim
  have right {a} (e : G.Adj a y) : a ∈ T := by
    rcases e with t|t|t
    · exact t.1
    · exact (hy t.1).elim
    exact (t.2.2.2.1.2 rfl).elim
  have low := (twoTest h).mpr ⟨fun e => hy (left e),fun ⟨a,b,l,p,t⟩ =>
    independent (q.edge p) (left l) (right t)⟩
  obtain ⟨a,ta,d,td,ad⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨b,e⟩ := (q.covers a).mpr (eq ▸ (show a ∈ (↑W : Set V) from sub ta))
  obtain ⟨c,f⟩ := (q.covers d).mpr (eq ▸ (show d ∈ (↑W : Set V) from sub td))
  have bc : b ≠ c := fun t => ad (q.uniq (q.sym e) (t ▸ q.sym f : M b d))
  have nb := independent (q.edge e) ta
  have nc := independent (q.edge f) td
  have edge : G.Adj b c := Or.inr (Or.inr ⟨nb,nc,(q.ends e).2,(q.ends f).2,bc⟩)
  have route := threeSteps h (Or.inr (Or.inl ⟨ta,hx⟩)) e edge (q.sym f)
    (Or.inl ⟨td,hy⟩) (fun t => nc (q.uniq (q.sym e) t ▸ ta))
  have high : ell G M x y ≤ ↑(3 : ℕ) := ell_le.mpr ⟨_,route,le_rfl⟩
  obtain ⟨P,pm,_⟩ := flipBound h route
  obtain ⟨Q,_,v,_⟩ := minimumCost h ⟨_,pm⟩
  refine ⟨⟨_,pm⟩,M,h,?_⟩
  change (↑(2 : ℕ) : ℕ∞) < ell G M x y at low
  change ell G M x y = ↑(3 : ℕ)
  rw [v,ENat.natCast_lt_natCast] at low
  rw [v,ENat.natCast_le_natCast] at high
  rw [v,ENat.natCast_inj]
  omega

/-- For every positive r the proposed ceiling is two on this order. -/
theorem allParameters (r : ℕ) (pos : 0 < r) :
    ∃ G : SimpleGraph (Fin (4*r+4)), Extendable G r ∧ (∃ P, PM G Set.univ P) ∧
      ∃ x y M, Near G M x y ∧ ell G M x y = 3 ∧
        (((2*r+2+r)/(r+1) : ℕ) : ℕ∞) < ell G M x y := by
  let x : Fin (4*r+4) := ⟨0,by omega⟩
  let y : Fin (4*r+4) := ⟨1,by omega⟩
  have ne : x ≠ y := by simp [x,y]
  have enough : r+2 ≤ (univ \ ({x,y} : Finset (Fin (4*r+4)))).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair ne]
    omega
  obtain ⟨T,t,c⟩ := exists_subset_card_eq enough
  have hx : x ∉ T := fun l => (mem_sdiff.mp (t l)).2 (by simp)
  have hy : y ∉ T := fun l => (mem_sdiff.mp (t l)).2 (by simp)
  have order := Fintype.card_fin (4*r+4)
  obtain ⟨p,M,h,l⟩ := familyWitness pos ne hx hy c order
  refine ⟨_,familyExtendable hx hy c order,p,x,y,M,h,l,?_⟩
  rw [l]
  change (↑((2*r+2+r)/(r+1) : ℕ) : ℕ∞) < ↑(3 : ℕ)
  rw [ENat.natCast_lt_natCast,Nat.div_lt_iff_lt_mul (by omega)]
  omega

end Blossom
