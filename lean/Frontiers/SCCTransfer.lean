module
public import ClosedPart
public import Mathlib.Data.ENat.Lattice

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Ports
variable {V : Type} {G : Graph V V} {M N : Edges V V} {i j a b x y : V}
variable {C H S : Finset V} {n m : ℕ}

theorem concatTrip (t : trip G M i b n) (p : (a,b) ∈ M) (u : trip G M a j m) :
    trip G M i j (n+m) := by
  obtain ⟨_,w⟩ := t
  induction w with
  | last g =>
    obtain ⟨_,r⟩ := u
    rw [Nat.add_comm]
    exact ⟨_,.step g p r⟩
  | step e q _ ih =>
    obtain ⟨_,r⟩ := ih p
    rw [Nat.succ_add]
    exact ⟨_,.step e q r⟩

theorem crossUpper (p : (a,b) ∈ M) :
    cost G M i j ≤ cost G (restrict M H) i b + cost G (restrict M C) a j := by
  unfold cost
  split
  all_goals
    split
    · split
      · rename_i h l r
        have t := concatTrip (subTrip (filter_subset _ _) (Nat.find_spec l)) p
          (subTrip (filter_subset _ _) (Nat.find_spec r))
        first
        | rw [← ENat.natCast_add,ENat.natCast_le_natCast]; exact Nat.find_min' h t
        | exact (h ⟨_,t⟩).elim
      · simp
    · simp

/-- An excursion back up a cut can be discarded at the next downward crossing.
    This argument applies even to walks with repetitions. -/
theorem splitTrip (cl : Closed G H) (lo : j ∉ H) 
    (same : ∀ ⦃u v⦄, (u,v) ∈ M → u ∉ H → v ∈ H → u = a ∧ v = b)
    (low : ∀ ⦃u v⦄, (u,v) ∈ M → v ∉ H → (u,v) ∈ restrict M C)
    (t : trip G M i j n) :
    (i ∈ H → ∃ r s, trip G (restrict M H) i b r ∧ trip G (restrict M C) a j s ∧ r+s ≤ n) ∧
    (i ∉ H → ∃ s, (trip G (restrict M C) i j s ∨ trip G (restrict M C) a j s) ∧ s ≤ n) := by
  obtain ⟨_,w⟩ := t
  induction w with
  | last g =>
    exact ⟨fun hi => (lo (cl hi g)).elim,fun _ => ⟨1,Or.inl ⟨_,.last g⟩,le_rfl⟩⟩
  | @step i j v u n P e p _ ih =>
    have aux := ih lo
    by_cases hu : u ∈ H
    · obtain ⟨r,s,⟨_,g⟩,f,l⟩ := aux.1 hu
      refine ⟨fun h => ⟨r+1,s,⟨_,.step e (restricted.mpr ⟨p,hu,cl h e⟩) g⟩,f,by omega⟩,
        fun _ => ⟨s,Or.inr f,by omega⟩⟩
    obtain ⟨s,f,l⟩ := aux.2 hu
    by_cases hv : v ∈ H
    · obtain ⟨rfl,rfl⟩ := same p hu hv
      have g := f.elim id id
      exact ⟨fun _ => ⟨1,s,⟨_,.last e⟩,g,by omega⟩,fun _ => ⟨s,Or.inr g,by omega⟩⟩
    refine ⟨fun h => (hv (cl h e)).elim,fun _ => ?_⟩
    rcases f with ⟨_,f⟩|f
    · exact ⟨s+1,Or.inl ⟨_,.step e (low p hv) f⟩,by omega⟩
    exact ⟨s,Or.inr f,by omega⟩

theorem cutCost (cl : Closed G H) (hi : i ∈ H) (lo : j ∉ H)
    (p : (a,b) ∈ M)
    (same : ∀ ⦃u v⦄, (u,v) ∈ M → u ∉ H → v ∈ H → u = a ∧ v = b)
    (low : ∀ ⦃u v⦄, (u,v) ∈ M → v ∉ H → (u,v) ∈ restrict M C) :
    cost G M i j = cost G (restrict M H) i b + cost G (restrict M C) a j := by
  apply le_antisymm (crossUpper p)
  apply lower
  intro n t
  obtain ⟨r,s,u,v,l⟩ := (splitTrip cl lo same low t).1 hi
  exact (add_le_add (upper u) (upper v)).trans (by rw [← ENat.natCast_add]; exact ENat.natCast_le_natCast.mpr l)

theorem lowCost (cl : Closed G H) (lo : j ∉ H)
    (cross : ∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ H ↔ v ∈ H))
    (low : ∀ ⦃u v⦄, (u,v) ∈ M → v ∉ H → (u,v) ∈ restrict M C) :
    cost G M i j = cost G (restrict M C) i j := by
  apply le_antisymm (lower fun _ t => upper (subTrip (filter_subset _ _) t))
  apply lower
  rintro n ⟨_,w⟩
  apply upper
  suffices i ∉ H ∧ trip G (restrict M C) i j n from this.2
  induction w with
  | last g => exact ⟨fun h => lo (cl h g),_,.last g⟩
  | step e p _ ih =>
    obtain ⟨nh,_,g⟩ := ih lo
    have hv := mt (cross p).mpr nh
    exact ⟨fun h => hv (cl h e),_,.step e (low p hv) g⟩

theorem crossing (h : Defect G M S i j) (sub : H ⊆ S) (cl : Closed G H)
    (hi : i ∈ H) (hj : j ∉ H) :
    ∃ a b, a ∈ S \ H ∧ b ∈ H ∧ (a,b) ∈ M ∧
      ∀ ⦃u v⦄, (u,v) ∈ M → u ∉ H → v ∈ H → u = a ∧ v = b := by
  obtain ⟨s,c⟩ := mates h sub cl
  rw [erase_eq_of_notMem hj] at s
  have t := card_sdiff_add_card_eq_card s
  have l := card_erase_add_one hi
  obtain ⟨b,e⟩ := card_eq_one.mp (show (H \ post M (H.erase i)).card = 1 by omega)
  obtain ⟨hb,nb⟩ := mem_sdiff.mp (show b ∈ H \ post M (H.erase i) by simp [e])
  obtain ⟨a,p⟩ := mem_cols.mp (h.colAt.mpr ⟨fun q => hj (q ▸ hb),sub hb⟩)
  have ha : a ∉ H := fun z => nb (mem_post.mpr ⟨a,mem_erase.mpr ⟨(h.rowAt.mp (row p)).1,z⟩,p⟩)
  refine ⟨a,b,mem_sdiff.mpr ⟨(h.rowAt.mp (row p)).2,ha⟩,hb,p,?_⟩
  intro u v f hu hv
  have eq : v = b := by
    apply mem_singleton.mp
    rw [← e]
    apply mem_sdiff.mpr
    refine ⟨hv,?_⟩
    intro m
    obtain ⟨z,hz,g⟩ := mem_post.mp m
    exact hu (h.block.1.right g f ▸ (mem_erase.mp hz).2)
  subst v
  exact ⟨h.block.1.right f p,rfl⟩

theorem crossPieces (h : Defect G M S i j) (sub : H ⊆ S) (cl : Closed G H)
    (hi : i ∈ H) (hj : j ∉ H) (ha : a ∈ S \ H) (hb : b ∈ H) (p : (a,b) ∈ M)
    (same : ∀ ⦃u v⦄, (u,v) ∈ M → u ∉ H → v ∈ H → u = a ∧ v = b) :
    Defect G (restrict M H) H i b ∧ Defect G (restrict M (S \ H)) (S \ H) a j := by
  have l := (mem_sdiff.mp ha).2
  refine ⟨⟨hi,hb,h.block.1.sub (filter_subset _ _),?_,?_⟩,
    ⟨ha,mem_sdiff.mpr ⟨h.right,hj⟩,h.block.1.sub (filter_subset _ _),?_,?_⟩⟩
  · ext u
    constructor
    · intro m
      obtain ⟨v,f⟩ := mem_rows.mp m
      obtain ⟨e,r,_⟩ := restricted.mp f
      exact mem_erase.mpr ⟨(h.rowAt.mp (row e)).1,r⟩
    intro m
    obtain ⟨z,r⟩ := mem_erase.mp m
    obtain ⟨v,e⟩ := mem_rows.mp (h.rowAt.mpr ⟨z,sub r⟩)
    exact row (restricted.mpr ⟨e,r,cl r (h.block.1.edge e)⟩)
  · ext v
    constructor
    · intro m
      obtain ⟨u,f⟩ := mem_cols.mp m
      obtain ⟨e,r,t⟩ := restricted.mp f
      refine mem_erase.mpr ⟨?_,t⟩
      rintro rfl
      exact l (h.block.1.right e p ▸ r)
    intro m
    obtain ⟨z,r⟩ := mem_erase.mp m
    obtain ⟨u,e⟩ := mem_cols.mp (h.colAt.mpr ⟨fun q => hj (q ▸ r),sub r⟩)
    exact col (restricted.mpr ⟨e,by_contra fun f => z (same e f r).2,r⟩)
  · ext u
    constructor
    · intro m
      obtain ⟨v,f⟩ := mem_rows.mp m
      obtain ⟨e,r,t⟩ := restricted.mp f
      refine mem_erase.mpr ⟨?_,r⟩
      rintro rfl
      exact (mem_sdiff.mp t).2 (h.block.1.left p e ▸ hb)
    intro m
    obtain ⟨z,r⟩ := mem_erase.mp m
    obtain ⟨s,t⟩ := mem_sdiff.mp r
    obtain ⟨v,e⟩ := mem_rows.mp ((h.rowAt (u := u)).mpr ⟨fun q => t (q.symm ▸ hi),s⟩)
    exact row (restricted.mpr ⟨e,r,mem_sdiff.mpr
      ⟨(h.colAt.mp (col e)).2,fun f => z (same e t f).1⟩⟩)
  · ext v
    constructor
    · intro m
      obtain ⟨u,f⟩ := mem_cols.mp m
      obtain ⟨e,_,t⟩ := restricted.mp f
      exact mem_erase.mpr ⟨(h.colAt.mp (col e)).1,t⟩
    intro m
    obtain ⟨z,r⟩ := mem_erase.mp m
    obtain ⟨s,t⟩ := mem_sdiff.mp r
    obtain ⟨u,e⟩ := mem_cols.mp (h.colAt.mpr ⟨z,s⟩)
    exact col (restricted.mpr ⟨e,mem_sdiff.mpr
      ⟨(h.rowAt.mp (row e)).2,fun f => t (cl f (h.block.1.edge e))⟩,r⟩)

/-- An arbitrary topological numbering with one rank per strong component. -/
structure Ranking (G : Graph V V) where
  rank : V → ℕ
  mono : ∀ ⦃u v⦄, G u v → rank u ≤ rank v
  exactClass : ∀ u v, rank u = rank v ↔ Arc G u v ∧ Arc G v u

/-- Rank by the size of the predecessor set, breaking ties by its finite index. -/
theorem hasRanking [Fintype V] (G : Graph V V) : Nonempty (Ranking G) := by
  let P := fun v => univ.filter (fun u => Arc G u v)
  let e := Fintype.equivFin (Finset V)
  let N := Fintype.card (Finset V)
  let code := fun S : Finset V => S.card*N + (e S).val
  have strict {S T : Finset V} (h : S.card < T.card) : code S < code T := by
    have l := Nat.mul_le_mul_right N h
    rw [Nat.succ_mul] at l
    have b : (e S).val < N := (e S).isLt
    unfold code; omega
  have sub {u v} (p : Arc G u v) : P u ⊆ P v := by
    induction p with
    | root => exact Subset.refl _
    | next _ g ih =>
      intro i h
      exact mem_filter.mpr ⟨mem_univ _,.next (mem_filter.mp (ih h)).2 g⟩
  refine ⟨⟨fun v => code (P v),?_,?_⟩⟩
  · intro u v g
    have a := sub (Arc.next .root g)
    by_cases h : P u = P v
    · rw [h]
    exact (strict (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨a,h⟩))).le
  intro u v
  constructor
  · intro h
    have b : (P u).card = (P v).card := by
      rcases lt_trichotomy (P u).card (P v).card with l|l|l
      · exact (h.not_lt (strict l)).elim
      · exact l
      exact (h.symm.not_lt (strict l)).elim
    have eq : P u = P v := by
      apply e.injective
      apply Fin.ext
      unfold code at h
      rwa [b,Nat.add_left_cancel_iff] at h
    have root (a) : a ∈ P a := mem_filter.mpr ⟨mem_univ _,.root⟩
    exact ⟨(mem_filter.mp (show u ∈ P v by rw [← eq]; exact root u)).2,
      (mem_filter.mp (show v ∈ P u by rw [eq]; exact root v)).2⟩
  rintro ⟨a,b⟩
  rw [Subset.antisymm (sub a) (sub b)]

namespace Ranking
variable (r : Ranking G)

def Suffix (S : Finset V) := ∀ ⦃u v⦄, u ∈ S → r.rank u ≤ r.rank v → v ∈ S
def Class (C : Finset V) := ∃ u ∈ C, ∀ v, v ∈ C ↔ r.rank u = r.rank v

/-- Each recursive step removes the first remaining class. A skipped class
    is perfectly matched. The terminal remainder is matched within classes. -/
inductive Chain : Finset V → Edges V V → V → V → ℕ∞ → Prop
  | skip {S H : Finset V} {M : Edges V V} {i j : V} {z : ℕ∞} : H ⊆ S → r.Suffix H → r.Class (S \ H) →
      Block G (restrict M (S \ H)) (S \ H) (S \ H) →
      (∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ H ↔ v ∈ H)) →
      Chain H (restrict M H) i j z → Chain S M i j z
  | stop {S H : Finset V} {M : Edges V V} {i j : V} : H ⊆ S → r.Suffix H → r.Class (S \ H) →
      Defect G (restrict M (S \ H)) (S \ H) i j →
      Block G (restrict M H) H H →
      (∀ ⦃u v⦄, (u,v) ∈ M → r.rank u = r.rank v) →
      Chain S M i j (cost G (restrict M (S \ H)) i j)
  | step {S H : Finset V} {M : Edges V V} {i j a b : V} {z : ℕ∞} : H ⊆ S → r.Suffix H → r.Class (S \ H) →
      Defect G (restrict M (S \ H)) (S \ H) a j →
      (a,b) ∈ M → G a b → r.rank a < r.rank b →
      (∀ ⦃u v⦄, (u,v) ∈ M → u ∉ H → v ∈ H → u = a ∧ v = b) →
      (∀ ⦃u v⦄, (u,v) ∈ M → u ∈ H → v ∈ H) →
      Chain H (restrict M H) i b z →
      Chain S M i j (z + cost G (restrict M (S \ H)) a j)

theorem stationary (h : Defect G M S i j) (s : r.Suffix S) (eq : r.rank i = r.rank j)
    (p : (x,y) ∈ M) : r.rank x = r.rank y := by
  have l := r.mono (h.block.1.edge p)
  let H := S.filter fun u => r.rank y ≤ r.rank u
  have cl : Closed G H := fun _ _ u e => mem_filter.mpr
    ⟨s (mem_filter.mp u).1 (r.mono e),(mem_filter.mp u).2.trans (r.mono e)⟩
  have both : i ∈ H ↔ j ∈ H := by simp [H,h.left,h.right,eq]
  have a := (noCross h (filter_subset _ _) cl both p).mpr
    (mem_filter.mpr ⟨(h.colAt.mp (col p)).2,le_rfl⟩)
  exact le_antisymm l (mem_filter.mp a).2

theorem internalFeasible [Fintype V] (pm : Diagonal G) (cls : r.Class C) (hi : i ∈ C) (hj : j ∈ C) :
    ∃ M, Defect G M C i j := by
  obtain ⟨_,_,mem⟩ := cls
  have e := ((mem i).mp hi).symm.trans ((mem j).mp hj)
  obtain ⟨M,m⟩ := (feasible pm).mpr (inside.mpr ((r.exactClass i j).mp e).2)
  have same : ∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ C ↔ v ∈ C) := by
    intro u v p
    rw [mem,mem,r.stationary m (fun _ _ _ _ => mem_univ _) e p]
  exact ⟨_,hi,hj,pieces m (subset_univ C) same⟩

theorem decompose {S : Finset V} {M : Edges V V} {i j : V} (h : Defect G M S i j) (s : r.Suffix S) :
    r.Chain S M i j (cost G M i j) := by
  obtain ⟨z,hz,least⟩ := exists_min_image S r.rank ⟨j,h.right⟩
  let H := S.filter fun u => r.rank z < r.rank u
  have sub : H ⊆ S := filter_subset _ _
  have hz' : z ∉ H := by simp [H]
  have lt : H.card < S.card :=
    card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_,hz,hz'⟩)
  have suffixH : r.Suffix H := fun _ _ hu l =>
    mem_filter.mpr ⟨s (sub hu) l,lt_of_lt_of_le (mem_filter.mp hu).2 l⟩
  have cl : Closed G H := fun _ _ hu e => suffixH hu (r.mono e)
  have cm (u : V) : u ∈ S \ H ↔ r.rank z = r.rank u := by
    constructor
    · intro f
      obtain ⟨l,t⟩ := mem_sdiff.mp f
      exact le_antisymm (least u l) (le_of_not_gt fun g => t (mem_filter.mpr ⟨l,g⟩))
    intro e
    exact mem_sdiff.mpr ⟨s hz e.le,fun g => e.not_lt (mem_filter.mp g).2⟩
  have cls : r.Class (S \ H) := ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩,cm⟩
  have low : ∀ ⦃u v⦄, (u,v) ∈ M → v ∉ H → (u,v) ∈ restrict M (S \ H) := by
    intro u v p hv
    exact restricted.mpr ⟨p,mem_sdiff.mpr ⟨(h.rowAt.mp (row p)).2,
      fun hu => hv (cl hu (h.block.1.edge p))⟩,mem_sdiff.mpr ⟨(h.colAt.mp (col p)).2,hv⟩⟩
  by_cases hj : j ∈ H
  · have hi : i ∈ H := by
      obtain ⟨u,l⟩ := mates h sub cl
      have q := card_le_card u
      by_contra b
      rw [l,erase_eq_of_notMem b,card_erase_of_mem hj] at q
      have := card_pos.mpr (show H.Nonempty from ⟨_,hj⟩)
      omega
    have cross : ∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ H ↔ v ∈ H) :=
      fun _ _ => noCross h sub cl (iff_of_true hi hj)
    have q : Defect G (restrict M H) H i j := ⟨hi,hj,pieces h sub cross⟩
    have p := pieces h (sdiff_subset (t := H) (s := S)) (by
      intro u v e
      simp only [mem_sdiff,(h.rowAt.mp (row e)).2,(h.colAt.mp (col e)).2,cross e])
    rw [erase_eq_of_notMem (show i ∉ S \ H by simp [hi]),
        erase_eq_of_notMem (show j ∉ S \ H by simp [hj])] at p
    rw [preserve cl hi cross]
    exact .skip sub suffixH cls p cross (decompose q suffixH)
  by_cases hi : i ∈ H
  · obtain ⟨a,b,ha,hb,p,same⟩ := crossing h sub cl hi hj
    obtain ⟨u,v⟩ := crossPieces h sub cl hi hj ha hb p same
    have e : r.rank a < r.rank b := by rw [← (cm _).mp ha]; exact (mem_filter.mp hb).2
    rw [cutCost cl hi hj p same low]
    exact .step sub suffixH cls v p (h.block.1.edge p) e same
      (fun _ _ f t => cl t (h.block.1.edge f)) (decompose u suffixH)
  have u := mem_sdiff.mpr ⟨h.left,hi⟩
  have v := mem_sdiff.mpr ⟨h.right,hj⟩
  have cross : ∀ ⦃x y⦄, (x,y) ∈ M → (x ∈ H ↔ y ∈ H) :=
    fun _ _ => noCross h sub cl (iff_of_false hi hj)
  have q := pieces h sub cross
  rw [erase_eq_of_notMem hi,erase_eq_of_notMem hj] at q
  have p := pieces h (sdiff_subset (t := H) (s := S)) (by
    intro x y f
    simp only [mem_sdiff,(h.rowAt.mp (row f)).2,(h.colAt.mp (col f)).2,cross f])
  rw [lowCost cl hj cross low]
  exact .stop sub suffixH cls ⟨u,v,p⟩ q
    (fun _ _ => r.stationary h s (((cm _).mp u).symm.trans ((cm _).mp v)))
termination_by S.card

theorem transfer [Fintype V] (h : Defect G M univ i j) :
    r.Chain univ M i j (ell G M) := by
  rw [h.globalCost]
  exact r.decompose h (fun _ _ _ _ => mem_univ _)

/-- Independent choices of internal matchings and crossing edges, without a
    global matching. The recursion processes the components in rank order. -/
inductive Route : Finset V → V → V → ℕ∞ → Prop
  | skip {S H : Finset V} {i j : V} {z : ℕ∞} : H ⊆ S → r.Suffix H → r.Class (S \ H) →
      Route H i j z → Route S i j z
  | stop {S H : Finset V} {M : Edges V V} {i j : V} : H ⊆ S → r.Suffix H → r.Class (S \ H) →
      Defect G M (S \ H) i j → Route S i j (cost G M i j)
  | step {S H : Finset V} {M : Edges V V} {i j a b : V} {z : ℕ∞} : H ⊆ S → r.Suffix H →
      r.Class (S \ H) → Defect G M (S \ H) a j → G a b → r.rank a < r.rank b →
      Route H i b z → Route S i j (z + cost G M a j)

theorem route {z : ℕ∞} (h : r.Chain S M i j z) : r.Route S i j z := by
  induction h with
  | skip s u c _ _ _ ih => exact .skip s u c ih
  | stop s u c m _ _ => exact .stop s u c m
  | step s u c m _ g l _ _ _ ih => exact .step s u c m g l ih

/-- Fill the other side of a rank cut by the given diagonal matching. -/
theorem pad (pm : Diagonal G) (h : Defect G M C i j) (sub : C ⊆ S)
    (cl : Closed G C ∨ Closed G (S \ C)) :
    ∃ N, Defect G N S i j ∧ cost G N i j = cost G M i j := by
  obtain ⟨N,d,eq⟩ := fill pm sub h
  refine ⟨N,d,?_⟩
  rcases cl with a|a
  · exact (preserve a h.left (fun _ _ => noCross d sub a
      (iff_of_true h.left h.right))).trans (by rw [eq])
  let B := S \ C
  have hi : i ∉ B := fun l => (mem_sdiff.mp l).2 h.left
  have hj : j ∉ B := fun l => (mem_sdiff.mp l).2 h.right
  have cross : ∀ ⦃u v⦄, (u,v) ∈ N → (u ∈ B ↔ v ∈ B) :=
    fun _ _ => noCross d sdiff_subset a (iff_of_false hi hj)
  have low : ∀ ⦃u v⦄, (u,v) ∈ N → v ∉ B → (u,v) ∈ restrict N C := by
    intro u v f l
    have inside (x : V) (s : x ∈ S) (t : x ∉ B) : x ∈ C :=
      Classical.byContradiction fun e => t (mem_sdiff.mpr ⟨s,e⟩)
    exact restricted.mpr ⟨f,inside _ (d.rowAt.mp (row f)).2 (mt (cross f).mp l),
      inside _ (d.colAt.mp (col f)).2 l⟩
  rw [lowCost a hj cross low,eq]

/-- Join the free row in the lower part to the incoming free column above the cut. -/
theorem joinAcross (sub : H ⊆ S) (cl : Closed G H)
    (l : Defect G M (S \ H) a j) (u : Defect G N H i b) (g : G a b) :
    ∃ T, Defect G T S i j ∧ cost G T i j = cost G N i b + cost G M a j := by
  obtain ⟨sa,ha⟩ := mem_sdiff.mp l.left
  obtain ⟨sj,hj⟩ := mem_sdiff.mp l.right
  have hi := u.left
  have hb := u.right
  have dj (v w : V) : Disjoint ((S \ H).erase v) (H.erase w) :=
    disjoint_left.mpr fun _ p q => (mem_sdiff.mp (mem_erase.mp p).2).2 (mem_erase.mp q).2
  obtain ⟨v,r,c⟩ := l.block.merge u.block (dj _ _) (dj _ _)
  have pa : a ∉ rows (M ∪ N) := by rw [r]; simp [ha]
  have pb : b ∉ cols (M ∪ N) := by rw [c]; simp [hb]
  let T := insert (a,b) (M ∪ N)
  have h : Defect G T S i j := by
    refine ⟨sub hi,sj,v.add g pa pb,?_,?_⟩
    · rw [show rows T = insert a (rows (M ∪ N)) from image_insert _ _ _,r]
      ext x; simp only [mem_insert,mem_union,mem_erase,mem_sdiff]; grind
    · rw [show cols T = insert b (cols (M ∪ N)) from image_insert _ _ _,c]
      ext x; simp only [mem_insert,mem_union,mem_erase,mem_sdiff]; grind
  have det (x y : V) : (x,y) ∈ T ↔ x = a ∧ y = b ∨ (x,y) ∈ M ∨ (x,y) ∈ N := by
    simp [T]
  have lo (x y : V) (e : (x,y) ∈ M) : x ∈ S \ H ∧ y ∈ S \ H :=
    ⟨(l.rowAt.mp (row e)).2,(l.colAt.mp (col e)).2⟩
  have up (x y : V) (e : (x,y) ∈ N) : x ∈ H ∧ y ∈ H :=
    ⟨(u.rowAt.mp (row e)).2,(u.colAt.mp (col e)).2⟩
  have same : ∀ ⦃x y⦄, (x,y) ∈ T → x ∉ H → y ∈ H → x = a ∧ y = b := by
    intro x y p hx hy
    rcases (det _ _).mp p with e|e|e
    · exact e
    · exact ((mem_sdiff.mp (lo _ _ e).2).2 hy).elim
    exact (hx (up _ _ e).1).elim
  have low : ∀ ⦃x y⦄, (x,y) ∈ T → y ∉ H → (x,y) ∈ restrict T (S \ H) := by
    intro x y p hy
    refine restricted.mpr ⟨p,?_⟩
    rcases (det _ _).mp p with ⟨_,rfl⟩|e|e
    · exact (hy hb).elim
    · exact lo _ _ e
    exact (hy (up _ _ e).2).elim
  have left : restrict T (S \ H) = M := by
    ext ⟨x,y⟩; rw [restricted,det]
    specialize lo x y; specialize up x y
    simp only [mem_sdiff] at lo ⊢
    grind
  have right : restrict T H = N := by
    ext ⟨x,y⟩; rw [restricted,det]
    specialize lo x y; specialize up x y
    simp only [mem_sdiff] at lo
    grind
  exact ⟨_,h,by rw [cutCost cl hi hj (show (a,b) ∈ T from mem_insert_self _ _) same low,
    left,right]⟩

theorem realize (pm : Diagonal G) {z : ℕ∞} (p : r.Route S i j z) :
    ∃ M, Defect G M S i j ∧ cost G M i j = z := by
  have closed {H} (s : r.Suffix H) : Closed G H := fun _ _ f g => s f (r.mono g)
  induction p with
  | skip sub s _ _ ih =>
    obtain ⟨_,h,rfl⟩ := ih
    exact pad pm h sub (.inl (closed s))
  | stop sub s _ h =>
    exact pad pm h sdiff_subset (.inr (by rw [Finset.sdiff_sdiff_eq_self sub]; exact closed s))
  | step sub s _ h g _ _ ih =>
    obtain ⟨_,q,rfl⟩ := ih
    exact joinAcross sub (closed s) h q g

theorem attainable [Fintype V] (pm : Diagonal G) (i j : V) (z : ℕ∞) :
    (∃ M, Defect G M univ i j ∧ ell G M = z) ↔ r.Route univ i j z := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact r.route (r.transfer h)
  intro p
  obtain ⟨M,h,e⟩ := r.realize pm p
  exact ⟨M,h,h.globalCost.trans e⟩

end Ranking
end Ports
end Matching
