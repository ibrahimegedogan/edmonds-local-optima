module
public import IndependentSets

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopIS
variable {L R : Type} {G : Graph L R} {X S A T P W : Finset L} {Y B Q : Finset R} {c r k n : ℕ}

theorem longSide (h : Stable G X Y r A B) (l : A.card+B.card < alpha G X Y) :
    r < (X \ A).card ∨ r < (Y \ B).card := by
  by_contra! p
  obtain ⟨S,T,i,e⟩ := maxPair G X Y
  have := hallSide (stableHall h) i ((card_le_card (sdiff_subset_sdiff i.left Subset.rfl)).trans p.1)
  have := hallSide (stableHall (turn h)) i.turn
    ((card_le_card (sdiff_subset_sdiff i.right Subset.rfl)).trans p.2)
  have := card_sdiff_add_card_inter S A
  have := card_sdiff_add_card_inter T B
  have b := card_sdiff_add_card_inter A S
  have d := card_sdiff_add_card_inter B T
  rw [inter_comm] at b d
  omega

theorem subScore (h : Stable G X Y r A B) (sm : A.card < r) (t : T ⊆ A) :
    score G Y T ≤ score G Y A := by
  have p := h.1.contained
  have eq := isRest h (by omega)
  have sub : B ⊆ rest G Y T := p.trans (sdiff_subset_sdiff Subset.rfl (nbMono t))
  have i := complete G Y (t.trans h.1.left)
  have z := completeSize G Y A
  rw [← eq] at z
  have := completeSize G Y T
  by_contra! bad
  have l := card_sdiff_add_card_eq_card sub
  have a := card_le_card t
  obtain ⟨W,w,u⟩ := exists_subset_card_eq (show A.card-T.card+1 ≤ (rest G Y T \ B).card by omega)
  have b : Disjoint W B := disjoint_left.mpr fun _ j => (mem_sdiff.mp (w j)).2
  have v : Indep G X Y T (W ∪ B) := by
    have q := union_subset (w.trans sdiff_subset) sub
    exact ⟨i.left,q.trans i.right,fun _ l _ m => i.clear _ l _ (q m)⟩
  have k := h.2 T _ v (by
    rw [sdiff_eq_empty_iff_subset.mpr t,card_empty,zero_add]
    exact (card_le_card (show (W ∪ B) \ B ⊆ W by intro x; simp; tauto)).trans (by omega))
  rw [card_union_of_disjoint b] at k
  omega

theorem eqThree (h : Stable G X Y r A B) (sm : A.card < r) (w : W ⊆ X)
    (l : (W \ A).card ≤ r) : score G Y W ≤ score G Y A := by
  have e := isRest h (by omega)
  have q : rest G Y (A ∪ W) ⊆ B := by
    rw [e]
    exact sdiff_subset_sdiff Subset.rfl (nbMono subset_union_left)
  have z := h.2 _ _ (complete G Y (union_subset h.1.left w)) (by
    rw [sdiff_eq_empty_iff_subset.mpr q,card_empty,add_zero]
    exact (card_le_card (show (A ∪ W) \ A ⊆ W \ A by intro x; simp)).trans l)
  rw [e] at z
  have := completeSize G Y A
  have := completeSize G Y (A ∪ W)
  have := supermod G Y A W
  have := subScore h sm (T := A ∩ W) inter_subset_left
  omega

def Least (G : Graph L R) (Y : Finset R) (P T : Finset L) :=
  T ⊆ P ∧ ∀ W ⊆ P, score G Y W ≤ score G Y T ∧
    (score G Y W = score G Y T → T ⊆ W)

theorem leastExists (G : Graph L R) (Y : Finset R) (P : Finset L) :
    ∃! T, Least G Y P T := by
  obtain ⟨A,a,t⟩ := exists_max_image P.powerset (score G Y) ⟨P,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨T,b,v⟩ := exists_min_image (P.powerset.filter fun U => score G Y U = score G Y A)
    card ⟨A,mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨p,y⟩ := mem_filter.mp b
  have q := mem_powerset.mp p
  have opt : Least G Y P T := by
    refine ⟨q,fun W l => ⟨(t _ (mem_powerset.mpr l)).trans_eq y.symm,fun h => ?_⟩⟩
    have z := mem_powerset.mpr (show T ∩ W ⊆ P from inter_subset_left.trans q)
    have := t _ z
    have := t _ (mem_powerset.mpr (union_subset q l))
    have := supermod G Y T W
    exact (eq_of_subset_of_card_le inter_subset_left
      (v (T ∩ W) (mem_filter.mpr ⟨z,by omega⟩))).symm.subset.trans inter_subset_right
  refine ⟨T,opt,fun U u => ?_⟩
  have eq := le_antisymm (opt.2 U u.1).1 (u.2 T q).1
  exact Subset.antisymm ((u.2 T q).2 eq.symm) ((opt.2 U u.1).2 eq)

theorem compressed (h : Stable G X Y r A B) (sm : A.card < r)
    (s : A ⊆ P) (p : P ⊆ X) (t : P.card ≤ r) (u : Least G Y P T) :
    T ⊆ A ∧ Stable G X Y r T (rest G Y T) ∧ T.card+(rest G Y T).card = A.card+B.card := by
  have l := eqThree h sm (u.1.trans p) ((card_le_card (sdiff_subset.trans u.1)).trans t)
  have z := le_antisymm (u.2 A s).1 l
  have q := (u.2 A s).2 z
  have e := isRest h (by omega)
  have size : T.card+(rest G Y T).card = A.card+B.card := by
    rw [e]
    have := completeSize G Y A
    have := completeSize G Y T
    omega
  refine ⟨q,⟨complete G Y (u.1.trans p),?_⟩,size⟩
  intro W D i b
  have v := eqThree h sm i.left ((card_le_card (sdiff_subset_sdiff Subset.rfl q)).trans
    (by omega : (W \ T).card ≤ r))
  have := card_le_card i.contained
  have := completeSize G Y T
  have := completeSize G Y W
  omega

/-- It suffices to take every block from any pool of at most twice the parameter. -/
def Blocks (X : Finset L) (c r : ℕ) (Z : Finset (Finset L)) :=
  Z.card ≤ 2^(2*c) ∧ (∀ z ∈ Z, z ⊆ X ∧ z.card = X.card-r) ∧
  ∀ A ⊆ X, A.card < c → r < (X \ A).card → ∃ z ∈ Z, Disjoint A z

theorem blockPool (X : Finset L) (c r : ℕ) (l : X.card ≤ r+c) (cr : c ≤ r) :
    ∃ Z, Blocks X c r Z := by
  obtain ⟨U,q,s⟩ := exists_subset_card_eq (min_le_left X.card (2*c))
  let Z := U.powerset.filter fun z => z.card = X.card-r
  have b : Z.card ≤ 2^(2*c) := (card_le_card (filter_subset _ _)).trans (by
    rw [card_powerset,s]; exact Nat.pow_le_pow_right (by decide) (min_le_right _ _))
  refine ⟨Z,b,fun z h => ⟨(mem_powerset.mp (mem_filter.mp h).1).trans q,
    (mem_filter.mp h).2⟩,fun A a t w => ?_⟩
  have := card_sdiff_add_card_eq_card a
  have := card_sdiff_add_card_inter U A
  have := card_le_card (show U ∩ A ⊆ A from inter_subset_right)
  obtain ⟨z,u,e⟩ := exists_subset_card_eq (show X.card-r ≤ (U \ A).card by omega)
  exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (u.trans sdiff_subset),e⟩,
    disjoint_left.mpr (fun _ i j => (mem_sdiff.mp (u j)).2 i)⟩

def Listed (G : Graph L R) (X : Finset L) (Y : Finset R) (c r n : ℕ) (Z : Finset (Finset L)) :=
  ∃ z ∈ Z, ∃ T, Least G Y (X \ z) T ∧ T.card ≤ c-1 ∧ Stable G X Y r T (rest G Y T) ∧
    T.card+(rest G Y T).card = n

theorem onSide {Z : Finset (Finset L)} (h : Stable G X Y r A B) (z : Blocks X c r Z)
    (a : X.card ≤ r+c) (u : c ≤ r) (v : r < (X \ A).card) :
    Listed G X Y c r (A.card+B.card) Z := by
  have := card_sdiff_add_card_eq_card h.1.left
  obtain ⟨W,b,d⟩ := z.2.2 A h.1.left (by omega) v
  obtain ⟨q,t⟩ := z.2.1 W b
  obtain ⟨T,l,_⟩ := leastExists G Y (X \ W)
  have e : A ⊆ X \ W := fun x i => mem_sdiff.mpr ⟨h.1.left i,disjoint_left.mp d i⟩
  have := card_sdiff_add_card_eq_card q
  obtain ⟨f,g,k⟩ := compressed h (by omega) e sdiff_subset (by omega) l
  exact ⟨_,b,T,l,by have := card_le_card f; omega,g,k⟩

theorem candidates (G : Graph L R) (X : Finset L) (Y : Finset R)
    (eq : alpha G X Y = r+c) (l : c ≤ r) :
    ∃ Z D, Blocks X c r Z ∧ Blocks Y c r D ∧
    ∀ A B, Stable G X Y r A B → A.card+B.card < alpha G X Y →
      Listed G X Y c r (A.card+B.card) Z ∨ Listed (rev G) Y X c r (A.card+B.card) D := by
  have x := (shore G X Y).trans_eq eq
  have y := (shore (rev G) Y X).trans_eq ((alphaTurn G X Y).trans eq)
  obtain ⟨Z,z⟩ := blockPool X c r x l
  obtain ⟨D,d⟩ := blockPool Y c r y l
  refine ⟨_,_,z,d,fun A B h t => ?_⟩
  rcases longSide h t with e|e
  · exact Or.inl (onSide h z x l e)
  exact Or.inr (by rw [add_comm]; exact onSide (turn h) d y l e)

end TopIS
