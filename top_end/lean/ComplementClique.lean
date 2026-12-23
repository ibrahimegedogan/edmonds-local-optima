module
public import CliqueGraph

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopIS
namespace Reduction
variable {V : Type} {H : Finset (Finset V)} {S : Finset V} {k : ℕ}

theorem tally (pos : 3 ≤ k) {Z : Finset (Left V)} (simple : H ⊆ powersetCard 2 S)
    (z : co k ≤ Z.card) (low : Z.card ≤ k + (lost H Z).card) : Clique S H k := by
  let T := S.filter fun x => label x ∈ Z
  have s : lost H Z ⊆ powersetCard 2 T := by
    intro e l
    obtain ⟨h,_,w⟩ := mem_filter.mp l
    obtain ⟨a,t⟩ := mem_powersetCard.mp (simple h)
    exact mem_powersetCard.mpr ⟨fun x m => mem_filter.mpr ⟨a m,w x m⟩,t⟩
  have a : (T.disjSum (∅ : Finset ℕ)).disjSum (lost H Z) ⊆ Z := by
    rintro ((x|i)|e) l
    · exact (mem_filter.mp (inl_mem_disjSum.mp (inl_mem_disjSum.mp l))).2
    · simp at l
    exact (mem_filter.mp (inr_mem_disjSum.mp l)).2.1
  have l := card_le_card a
  rw [card_disjSum,card_disjSum,card_empty] at l
  have w := card_le_card s
  rw [card_powersetCard] at w
  have b := Nat.choose_le_choose 2 (show T.card ≤ k by omega)
  unfold co at z
  have e : T.card = k := by
    by_contra ne
    have := Nat.choose_le_choose 2 (show T.card ≤ k-1 by omega)
    have r := Nat.choose_succ_right k 1 (by omega)
    rw [Nat.choose_one_right,show 1+1=2 from rfl] at r
    omega
  refine ⟨T,filter_subset _ _,e,?_⟩
  have eq := eq_of_subset_of_card_le s (by rw [card_powersetCard]; omega)
  rw [← eq]
  exact filter_subset _ _

theorem makeOmission (h : Clique S H k) :
    ∃ Z ⊆ left S H k, Z.card = co k ∧ k.choose 2 ≤ (lost H Z).card := by
  obtain ⟨T,l,n,s⟩ := h
  let Z := (T.disjSum (∅ : Finset ℕ)).disjSum (powersetCard 2 T)
  have t : powersetCard 2 T ⊆ lost H Z := by
    intro e i
    refine mem_filter.mpr ⟨s i,inr_mem_disjSum.mpr i,fun x u => ?_⟩
    exact inl_mem_disjSum.mpr (inl_mem_disjSum.mpr ((mem_powersetCard.mp i).1 u))
  refine ⟨Z,disjSum_mono (disjSum_mono l (empty_subset _)) s,?_,?_⟩
  · simp [Z,n,co]
  simpa [n] using card_le_card t

theorem hallClique (pos : 3 ≤ k) (simple : H ⊆ powersetCard 2 S) :
    Hall graph (left S H k) (right S H k) (a S H k-co k) ↔ ¬ Clique S H k := by
  have wide : 2*co k+(k+1)+1+H.card ≤ a S H k := Nat.add_le_add_right (big S k) _
  obtain ⟨l,b⟩ := sizes S H k
  constructor
  · intro test g
    obtain ⟨Z,z,q,p⟩ := makeOmission g
    have t := card_sdiff_add_card_eq_card z
    have ne : (left S H k \ Z).Nonempty := card_pos.mp (by omega)
    have w := test _ sdiff_subset (by omega : (left S H k \ Z).card ≤ a S H k-co k)
    have h := lostCount simple sdiff_subset ne
    rw [Finset.sdiff_sdiff_eq_self z] at h
    unfold co at q
    omega
  intro neg W w t
  by_contra! h
  have ne : W.Nonempty := card_pos.mp (by omega)
  have := lostCount simple w ne
  have := card_sdiff_add_card_eq_card w
  exact neg (tally (Z := left S H k \ W) pos simple (by omega) (by omega))

theorem emptyStable {X : Finset L} {Y : Finset R} {G : Graph L R} {r : ℕ} :
    Stable G X Y r ∅ Y ↔ Hall G X Y r := by
  rw [hallIff (show Indep G X Y ∅ Y from ⟨empty_subset _,Subset.rfl,by simp⟩),sdiff_empty,sdiff_self]
  exact ⟨And.left,fun h => ⟨h,fun _ w _ => by simp [subset_empty.mp w]⟩⟩

theorem complementClique (simple : H ⊆ powersetCard 2 S) (pos : 3 ≤ k) (_cap : k ≤ S.card) :
    let X := left S H k
    let Y := right S H k
    gamma graph X Y (alpha graph X Y - co k) ≤ a S H k-(k+1) ↔ ¬ Clique S H k := by
  dsimp only
  rw [independence,gammaIff,← hallClique pos simple,← emptyStable]
  constructor
  · rintro ⟨A,B,h,l⟩
    obtain ⟨rfl,rfl⟩ := sole pos h l
    exact h
  intro h
  exact ⟨_,_,h,by rw [card_empty,zero_add,(sizes S H k).2]⟩

end Reduction
end TopIS
