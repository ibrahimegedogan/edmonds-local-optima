module
public import Projection

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y Q Z D : Finset V} {P H C W : Edges V}
  {E : Finset V → Finset V} {Bq : Finset V → Edges V}

def menu (G : Edges V) (J Z : Finset V) (E : Finset V → Finset V) (Q : Finset V) :=
  (clique (portSet G J Q)).filter fun e => Pattern G J Q Z (E Q ∪ e)

def must (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) :=
  (blocks G Y).filter fun Q => ¬Pattern G J Q Z (E Q)

def eligible (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) :=
  inside G J ∪ (blocks G Y).biUnion (menu G J Z E)

def prize (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) :=
  (must G J Y Z E).biUnion (menu G J Z E)

def reward (P : Edges V) (e : Finset V) := if e ∈ P then 1 else 0

def SeparateClasses (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) :=
  ∀ Q ∈ must G J Y Z E, ∀ T ∈ must G J Y Z E, ∀ a ∈ portSet G J Q,
    ∀ b ∈ portSet G J T, b ∈ rows (hub G J Y) J a → Q = T

theorem rewardCount (P W : Edges V) : gain (reward P) W = (W ∩ P).card := by
  unfold gain reward
  rw [← sum_filter,filter_mem_eq_inter]; simp

theorem eligibleSub (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) :
    eligible G J Y Z E ⊆ hub G J Y := by
  apply union_subset (fillSub _ _ _)
  intro e t
  obtain ⟨Q,i,j⟩ := mem_biUnion.mp t
  exact cliqueSub i (mem_filter.mp j).1

theorem oneClassPair (p : Elementary G J) (m : PM G (J \ D) W) (d : D ⊆ J)
    (k : D.card = 2) (xv : x ∈ J) (i : e ∈ W) (j : f ∈ W) (u : e ⊆ rows G J x)
    (v : f ⊆ rows G J x) : e = f := by
  have le := (elementaryPorts p xv m d k).1
  exact card_le_one.mp (show (inside W (rows G J x)).card ≤ 1 by omega)
    e (mem_filter.mpr ⟨i,u⟩) f (mem_filter.mpr ⟨j,v⟩)

theorem portPairUnique (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (s : Special G J Y Z E)
    (m : PM (hub G J Y) (J \ exposed G J Y Z E) W)
    (q : Q ∈ blocks G Y) (i : e ∈ W) (j : f ∈ W) (u : e ⊆ portSet G J Q)
    (t : f ⊆ portSet G J Q) : e = f := by
  obtain ⟨x,k⟩ := card_pos.mp (by rw [m.1.two _ i]; decide : 0 < e.card)
  have b := coveredPorts v c h q (u k)
  exact oneClassPair (filledElementary v c h) m s.sub s.two (mem_filter.mp (u k)).1 i j
    (u.trans b) (t.trans b)

theorem allocationReward (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (s : Special G J Y Z E)
    (m : PM (hub G J Y) (J \ exposed G J Y Z E) W)
    (ok : ScoreOne (hub G J Y) J W) (r : Allocation G J Y Z E W Bq) :
    (∀ Q ∈ blocks G Y, (portSet G J Q).card ≤ 5 ∧ (Bq Q).card ≤ 1) ∧
    SeparateClasses G J Y Z E ∧ PM (eligible G J Y Z E) (J \ exposed G J Y Z E) W ∧
    (must G J Y Z E).card ≤ gain (reward (prize G J Y Z E)) W := by
  let C := blocks G Y
  let O := must G J Y Z E
  have cls (Q) (i : Q ∈ C) (e) (j : e ∈ Bq Q) : e ⊆ portSet G J Q :=
    fun _ l => (r.pattern _ i).1 (mem_union_right _ (memV.mpr ⟨_,j,l⟩))
  have uniq (Q) (i : Q ∈ C) : (Bq Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro e j f k
    exact portPairUnique v c h s m i (r.sub Q i j) (r.sub Q i k) (cls Q i _ j) (cls Q i _ k)
  have menu' (Q) (i : Q ∈ C) (e) (j : e ∈ Bq Q) : e ∈ menu G J Z E Q := by
    have eq : Bq Q = {e} := eq_singleton_iff_unique_mem.mpr
      ⟨j,fun f l => card_le_one.mp (uniq Q i) f l e j⟩
    have p := r.pattern Q i
    rw [eq,show verts ({e} : Edges V) = e by simp [verts]] at p
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨cls Q i _ j,m.1.two _ (r.sub _ i j)⟩,p⟩
  have ne (Q) (i : Q ∈ O) : (Bq Q).Nonempty := by
    by_contra n
    have p := r.pattern Q (mem_filter.mp i).1
    rw [not_nonempty_iff_eq_empty.mp n,show verts (∅ : Edges V) = ∅ by simp [verts],union_empty] at p
    exact (mem_filter.mp i).2 p
  choose e be using ne
  have b (Q) (i : Q ∈ O) := r.sub Q (mem_filter.mp i).1 (be _ i)
  have inj (Q) (i : Q ∈ O) (T) (j : T ∈ O) (l : e _ i = e _ j) : Q = T :=
    by_contra fun n => disjoint_left.mp (r.separate Q (mem_filter.mp i).1 T (mem_filter.mp j).1 n)
      (be _ i) (l.symm ▸ be _ j)
  refine ⟨fun Q i => ⟨?_,uniq Q i⟩,?_,⟨⟨?_,m.1.two,m.1.uniq⟩,m.2⟩,?_⟩
  · by_cases n : (portSet G J Q).Nonempty
    · obtain ⟨a,j⟩ := n
      exact (card_le_card (coveredPorts v c h i j)).trans
        (fivePorts (filledElementary v c h) (mem_filter.mp j).1 m s.sub s.two ok)
    rw [not_nonempty_iff_eq_empty.mp n,card_empty]; decide
  · intro Q i T j x a y t l
    have yv := (mem_filter.mp a).1
    apply inj Q i T j
    apply oneClassPair (filledElementary v c h) m s.sub s.two yv (b _ i) (b _ j)
    · exact (cls _ (mem_filter.mp i).1 _ (be _ i)).trans (coveredPorts v c h (mem_filter.mp i).1 a)
    have z := (cls _ (mem_filter.mp j).1 _ (be _ j)).trans (coveredPorts v c h (mem_filter.mp j).1 t)
    rw [sameRows (filledElementary v c h) yv l] at z
    exact z
  · intro f j
    by_cases a : f ∈ C.biUnion Bq
    · obtain ⟨Q,i,k⟩ := mem_biUnion.mp a
      exact mem_union_right _ (mem_biUnion.mpr ⟨Q,i,menu' Q i _ k⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨r.actual (mem_sdiff.mpr ⟨j,a⟩),fun _ l =>
      (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,j,l⟩))).1⟩)
  rw [rewardCount,← card_attach (s := must G J Y Z E)]
  apply card_le_card_of_injOn (fun i => e i.val i.2)
  · intro i _
    exact mem_inter.mpr ⟨b _ i.2,mem_biUnion.mpr ⟨_,i.2,menu' _ (mem_filter.mp i.2).1 _ (be _ i.2)⟩⟩
  exact fun i _ j _ l => Subtype.ext (inj _ i.2 _ j.2 l)



theorem rewardAllocation (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (s : Special G J Y Z E)
    (m : PM (eligible G J Y Z E) (J \ exposed G J Y Z E) W)
    (target : (must G J Y Z E).card ≤ gain (reward (prize G J Y Z E)) W) :
    ∃ Bq, Allocation G J Y Z E W Bq ∧ gain (reward (prize G J Y Z E)) W = (must G J Y Z E).card := by
  let C := blocks G Y
  let O := must G J Y Z E
  let P := prize G J Y Z E
  let A := W.filter fun e => e ∈ P ∨ e ∉ G
  have mw : PM (hub G J Y) (J \ exposed G J Y Z E) W :=
    ⟨m.1.mono (eligibleSub _ _ _ _ _),m.2⟩
  have r (e) (i : e ∈ A) : ∃ Q ∈ C, e ∈ menu G J Z E Q ∧ (e ∈ P → Q ∈ O) := by
    obtain ⟨j,k⟩ := mem_filter.mp i
    by_cases a : e ∈ P
    · obtain ⟨Q,b,t⟩ := mem_biUnion.mp a
      exact ⟨Q,(mem_filter.mp b).1,t,fun _ => b⟩
    obtain ⟨Q,b,t⟩ := mem_biUnion.mp ((mem_union.mp (m.1.sub j)).resolve_left
      (fun p => (k.resolve_left a) (mem_filter.mp p).1))
    exact ⟨Q,b,t,fun l => (a l).elim⟩
  choose! f b l pr using r
  have inj : Set.InjOn f A := by
    intro e i d j t
    have k := l d j
    rw [← t] at k
    exact portPairUnique v c h s mw (b _ i) (mem_filter.mp i).1 (mem_filter.mp j).1
      (mem_powersetCard.mp (mem_filter.mp (l _ i)).1).1 (mem_powersetCard.mp (mem_filter.mp k).1).1
  have sub : W ∩ P ⊆ A := fun _ i => mem_filter.mpr ⟨(mem_inter.mp i).1,.inl (mem_inter.mp i).2⟩
  have eq : (W ∩ P).image f = O := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun e i => pr e (sub i) (mem_inter.mp i).2
    rw [card_image_iff.mpr (inj.mono sub)]
    rw [rewardCount] at target
    exact target
  let R (Q) := A.filter fun e => f e = Q
  refine ⟨R,⟨fun _ _ _ j => (mem_filter.mp (mem_filter.mp j).1).1,?_,?_,?_⟩,?_⟩
  · intro Q i
    by_cases z : (R Q).Nonempty
    · obtain ⟨e,t⟩ := z
      obtain ⟨j,k⟩ := mem_filter.mp t
      have a : R Q = {e} := eq_singleton_iff_unique_mem.mpr ⟨t,fun d u =>
        inj (mem_filter.mp u).1 j ((mem_filter.mp u).2.trans k.symm)⟩
      rw [a,show verts ({e} : Edges V) = e by simp [verts],← k]
      exact (mem_filter.mp (l e j)).2
    rw [not_nonempty_iff_eq_empty.mp z,show verts (∅ : Edges V) = ∅ by simp [verts],union_empty]
    by_contra a
    have q : Q ∈ O := mem_filter.mpr ⟨i,a⟩
    rw [← eq] at q
    obtain ⟨e,j,r⟩ := mem_image.mp q
    exact z ⟨_,mem_filter.mpr ⟨sub j,r⟩⟩
  · intro Q _ T _ n
    exact disjoint_left.mpr fun _ i j => n ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)
  · intro e i
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    by_contra n
    have a : e ∈ A := mem_filter.mpr ⟨j,.inr n⟩
    exact k (mem_biUnion.mpr ⟨_,b e a,mem_filter.mpr ⟨a,rfl⟩⟩)
  rw [rewardCount]
  change (W ∩ P).card = O.card
  rw [← eq,card_image_iff.mpr (inj.mono sub)]

end General
