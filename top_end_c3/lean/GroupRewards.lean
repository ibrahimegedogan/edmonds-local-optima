module
public import FixedEdges

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

def groupMenu (G : Edges V) (J R Q : Finset V) :=
  (clique (portSet G J Q)).filter fun e => e ⊆ R ∧
    HasPM (touching (forb G) (Q ∩ R)) ((Q ∩ R) ∪ e)

def obligatory (G : Edges V) (Y R : Finset V) :=
  (blocks G Y).filter fun Q => ¬HasPM (forb G) (Q ∩ R)

def groupPrize (G : Edges V) (J Y R : Finset V) :=
  (obligatory G Y R).biUnion (groupMenu G J R)

def available (G : Edges V) (J Y R : Finset V) :=
  inside (hub G J Y) (J \ R) ∪ inside G (J ∩ R) ∪ (blocks G Y).biUnion (groupMenu G J R)

def CellTest (G : Edges V) (J Y R : Finset V) (k : ℕ) :=
  R ⊆ J ∪ Y ∧ (∀ Q ∈ blocks G Y, (portSet G J Q).card ≤ 3*k+2) ∧
    ∃ x y, x ≠ y ∧ ({x,y} : Finset V) ⊆ J \ R ∧
      ChainTest (hub G J Y) (available G J Y R) J x y k
        (reward (groupPrize G J Y R)) (obligatory G Y R).card

theorem availableSub (G : Edges V) (J Y R : Finset V) :
    available G J Y R ⊆ hub G J Y := by
  intro e i
  rcases mem_union.mp i with a|a
  · rcases mem_union.mp a with b|b
    · exact (mem_filter.mp b).1
    exact fillSub G J (blocks G Y) (mem_filter.mpr
      ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans inter_subset_left⟩)
  obtain ⟨Q,q,t⟩ := mem_biUnion.mp a
  exact cliqueSub q (mem_filter.mp t).1

theorem menuInside (i : e ∈ groupMenu G J R Q) : e ⊆ J ∩ R := by
  have s : e ⊆ portSet G J Q := (mem_powersetCard.mp (mem_filter.mp i).1).1
  exact subset_inter (s.trans (filter_subset _ _)) (mem_filter.mp i).2.1

theorem availablePart (m : PM (available G J Y R) (J \ Z) W) (s : Z ⊆ J \ R) :
    PM (available G J Y R) (J ∩ R) (inside W (J ∩ R)) := by
  apply tracksPM m.1
  · intro e i x t b
    rcases mem_union.mp (m.1.sub i) with a|a
    · rcases mem_union.mp a with l|l
      · exact ((mem_sdiff.mp ((mem_filter.mp l).2 t)).2 (mem_inter.mp b).2).elim
      exact (mem_filter.mp l).2
    obtain ⟨_,_,p⟩ := mem_biUnion.mp a
    exact menuInside p
  rw [m.2]
  exact fun _ i => mem_sdiff.mpr ⟨(mem_inter.mp i).1,fun t =>
    (mem_sdiff.mp (s t)).2 (mem_inter.mp i).2⟩

def replaced (G W : Edges V) (J Y R : Finset V) :=
  (inside W (J ∩ R)).filter fun e => e ∉ G ∨ e ∈ groupPrize G J Y R

theorem groupAllocation (v : verts G ⊆ X) (j : J ∈ ordinary G X) (u : Exterior G X J Y)
    (m : PM (available G J Y R) (J \ Z) W) (s : Z ⊆ J \ R) (two : Z.card = 2)
    (t : (obligatory G Y R).card ≤ gain (reward (groupPrize G J Y R)) W) :
    ∃ f : Finset V → Finset V, Set.InjOn f ↑(replaced G W J Y R) ∧
      (∀ e ∈ replaced G W J Y R, f e ∈ blocks G Y ∧ e ∈ groupMenu G J R (f e)) ∧
      obligatory G Y R ⊆ (replaced G W J Y R).image f := by
  let B := replaced G W J Y R
  let P := groupPrize G J Y R
  let O := obligatory G Y R
  have sub : B ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  have chooseQ (e) (i : e ∈ B) :
      ∃ Q, Q ∈ blocks G Y ∧ e ∈ groupMenu G J R Q ∧ (e ∈ P → Q ∈ O) := by
    by_cases p : e ∈ P
    · obtain ⟨Q,q,r⟩ := mem_biUnion.mp p
      exact ⟨_,(mem_filter.mp q).1,r,fun _ => q⟩
    have ng := (mem_filter.mp i).2.resolve_right p
    rcases mem_union.mp (m.1.sub (sub i)) with l|l
    · rcases mem_union.mp l with b|b
      · obtain ⟨x,a⟩ := card_pos.mp (by rw [m.1.two _ (sub i)]; decide : 0 < e.card)
        exact ((mem_sdiff.mp ((mem_filter.mp b).2 a)).2
          (mem_inter.mp ((mem_filter.mp (mem_filter.mp i).1).2 a)).2).elim
      exact (ng (mem_filter.mp b).1).elim
    obtain ⟨Q,q,r⟩ := mem_biUnion.mp l
    exact ⟨_,q,r,fun l => (p l).elim⟩
  choose! f q r o using chooseQ
  have inj : Set.InjOn f ↑B := by
    intro e i a l eq
    have p := q _ i
    have b : e ⊆ portSet G J (f e) := (mem_powersetCard.mp (mem_filter.mp (r _ i)).1).1
    have d : a ⊆ portSet G J (f a) := (mem_powersetCard.mp (mem_filter.mp (r _ l)).1).1
    rw [← eq] at d
    obtain ⟨x,h⟩ := card_pos.mp (by rw [m.1.two _ (sub i)]; decide : 0 < e.card)
    have z := coveredPorts v j u p (b h)
    exact oneClassPair (filledElementary v j u) ⟨m.1.mono (availableSub _ _ _ _),m.2⟩
      (s.trans sdiff_subset) two (mem_filter.mp (b h)).1 (sub i) (sub l) (b.trans z) (d.trans z)
  have inc : W ∩ P ⊆ B := by
    intro e l
    obtain ⟨i,p⟩ := mem_inter.mp l
    obtain ⟨_,_,a⟩ := mem_biUnion.mp p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨i,menuInside a⟩,.inr p⟩
  have a : (W ∩ P).image f ⊆ O := by
    intro Q i
    obtain ⟨e,l,rfl⟩ := mem_image.mp i
    exact o _ (inc l) (mem_inter.mp l).2
  have eq : (W ∩ P).image f = O := by
    apply eq_of_subset_of_card_le a
    rw [card_image_iff.mpr (inj.mono (show (↑(W ∩ P) : Set (Finset V)) ⊆ ↑B from fun _ i => inc i))]
    rwa [rewardCount] at t
  exact ⟨f,inj,fun e i => ⟨q _ i,r _ i⟩,eq.symm.subset.trans (image_mono f inc)⟩

end C3
