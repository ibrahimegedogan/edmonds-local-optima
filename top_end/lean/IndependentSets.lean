module
public import Defs
public import Mathlib.Data.Finset.Union

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopIS
variable {L R : Type} {G : Graph L R} {X S A T P W : Finset L} {Y B Q : Finset R} {c r k n : ℕ}

def nb (G : Graph L R) (Y : Finset R) (S : Finset L) := Y.filter fun y => ∃ x ∈ S, G x y

theorem nbSub (G : Graph L R) (Y : Finset R) (S : Finset L) : nb G Y S ⊆ Y := filter_subset _ _

theorem nbMono (h : S ⊆ T) : nb G Y S ⊆ nb G Y T := by
  intro y t
  obtain ⟨l,x,i,j⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨l,x,h i,j⟩

theorem nbUnion (G : Graph L R) (Y : Finset R) (S T : Finset L) :
    nb G Y (S ∪ T) = nb G Y S ∪ nb G Y T := by
  ext y
  simp only [nb,mem_filter,mem_union]
  grind

def score (G : Graph L R) (Y : Finset R) (S : Finset L) : ℤ :=
  (S.card : ℤ) - (nb G Y S).card

theorem supermod (G : Graph L R) (Y : Finset R) (S T : Finset L) :
    score G Y S + score G Y T ≤ score G Y (S ∩ T) + score G Y (S ∪ T) := by
  have h : nb G Y (S ∩ T) ⊆ nb G Y S ∩ nb G Y T :=
    subset_inter (nbMono inter_subset_left) (nbMono inter_subset_right)
  have := card_le_card h
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter (nb G Y S) (nb G Y T)
  unfold score
  rw [nbUnion]
  omega

def rev (G : Graph L R) : Graph R L := fun y x => G x y

structure Indep (G : Graph L R) (X : Finset L) (Y : Finset R) (A : Finset L) (B : Finset R) :
    Prop where
  left : A ⊆ X
  right : B ⊆ Y
  clear : ∀ x ∈ A, ∀ y ∈ B, ¬G x y

theorem Indep.turn (i : Indep G X Y A B) : Indep (rev G) Y X B A :=
  ⟨i.right,i.left,fun y h x l => i.clear x l y h⟩

def Stable (G : Graph L R) (X : Finset L) (Y : Finset R) (r : ℕ) (A : Finset L) (B : Finset R) :=
  Indep G X Y A B ∧ ∀ S T, Indep G X Y S T → (S \ A).card + (T \ B).card ≤ r →
    S.card + T.card ≤ A.card + B.card

theorem turn (h : Stable G X Y r A B) : Stable (rev G) Y X r B A :=
  ⟨h.1.turn,fun S T i l => by have := h.2 T S i.turn (by omega); omega⟩

def family (G : Graph L R) (X : Finset L) (Y : Finset R) :=
  (X.powerset ×ˢ Y.powerset).filter fun t => Indep G X Y t.1 t.2

theorem memFamily : (A,B) ∈ family G X Y ↔ Indep G X Y A B := by
  simp only [family,mem_filter,mem_product,mem_powerset]
  exact ⟨And.right,fun h => ⟨⟨h.left,h.right⟩,h⟩⟩

def alpha (G : Graph L R) (X : Finset L) (Y : Finset R) :=
  (family G X Y).sup fun z => z.1.card + z.2.card

theorem Indep.le (h : Indep G X Y A B) : A.card+B.card ≤ alpha G X Y :=
  Finset.le_sup (f := fun z : Finset L × Finset R => z.1.card+z.2.card) (memFamily.mpr h)

theorem maxPair (G : Graph L R) (X : Finset L) (Y : Finset R) :
    ∃ A B, Indep G X Y A B ∧ A.card+B.card = alpha G X Y := by
  have h : Indep G X Y X ∅ := ⟨Subset.rfl,empty_subset _,by simp⟩
  obtain ⟨⟨A,B⟩,m,v⟩ := exists_max_image (family G X Y) (fun z => z.1.card+z.2.card)
    ⟨_,memFamily.mpr h⟩
  exact ⟨_,_,memFamily.mp m,le_antisymm (memFamily.mp m).le (Finset.sup_le v)⟩

theorem alphaTurn (G : Graph L R) (X : Finset L) (Y : Finset R) :
    alpha (rev G) Y X = alpha G X Y := by
  obtain ⟨A,B,h,e⟩ := maxPair G X Y
  obtain ⟨C,D,l,f⟩ := maxPair (rev G) Y X
  have v : D.card + C.card ≤ alpha G X Y := l.turn.le
  have := h.turn.le
  omega

theorem shore (G : Graph L R) (X : Finset L) (Y : Finset R) : X.card ≤ alpha G X Y := by
  have h : Indep G X Y X ∅ := ⟨Subset.rfl,empty_subset _,by simp⟩
  simpa using h.le

theorem has (G : Graph L R) (X : Finset L) (Y : Finset R) (r : ℕ) :
    ∃ n, ∃ A B, Stable G X Y r A B ∧ A.card+B.card = n := by
  obtain ⟨A,B,h,e⟩ := maxPair G X Y
  exact ⟨_,A,B,⟨h,fun _ _ i _ => i.le.trans_eq e.symm⟩,rfl⟩

def gamma (G : Graph L R) (X : Finset L) (Y : Finset R) (r : ℕ) := Nat.find (has G X Y r)

theorem gammaIff : gamma G X Y r ≤ n ↔ ∃ A B, Stable G X Y r A B ∧ A.card+B.card ≤ n := by
  constructor
  · obtain ⟨A,B,h,l⟩ := Nat.find_spec (has G X Y r)
    exact fun z => ⟨_,_,h,l.trans_le z⟩
  rintro ⟨A,B,h,l⟩
  exact (Nat.find_min' (has G X Y r) ⟨A,B,h,rfl⟩).trans l

def Hall (G : Graph L R) (P : Finset L) (Q : Finset R) (r : ℕ) :=
  ∀ W ⊆ P, W.card ≤ r → W.card ≤ (nb G Q W).card

theorem stableHall (h : Stable G X Y r A B) : Hall G (X \ A) B r := by
  intro W s l
  have a : W ⊆ X := s.trans sdiff_subset
  have d : Disjoint W A := disjoint_left.mpr fun _ i => (mem_sdiff.mp (s i)).2
  have g : Indep G X Y (W ∪ A) (B \ nb G B W) := by
    refine ⟨union_subset a h.1.left,sdiff_subset.trans h.1.right,?_⟩
    intro x i y j p
    obtain ⟨t,u⟩ := mem_sdiff.mp j
    rcases mem_union.mp i with v|v
    · exact u (mem_filter.mpr ⟨t,x,v,p⟩)
    exact h.1.clear x v y t p
  have z := h.2 _ _ g (by
    rw [sdiff_eq_empty_iff_subset.mpr sdiff_subset,card_empty,add_zero]
    exact (card_le_card (show (W ∪ A) \ A ⊆ W by intro x; simp; tauto)).trans l)
  rw [card_union_of_disjoint d,card_sdiff_of_subset (nbSub _ _ _)] at z
  omega

theorem hallSide (h : Hall G (X \ A) B r) (i : Indep G X Y S Q)
    (l : (S \ A).card ≤ r) : (S \ A).card ≤ (B \ Q).card := by
  refine (h _ (sdiff_subset_sdiff i.left Subset.rfl) l).trans (card_le_card ?_)
  intro y z
  obtain ⟨b,x,q,t⟩ := mem_filter.mp z
  exact mem_sdiff.mpr ⟨b,fun u => i.clear x (mem_sdiff.mp q).1 y u t⟩

theorem hallIff (h : Indep G X Y A B) :
    Stable G X Y r A B ↔ Hall G (X \ A) B r ∧ Hall (rev G) (Y \ B) A r := by
  refine ⟨fun t => ⟨stableHall t,stableHall (turn t)⟩,fun ⟨u,v⟩ => ⟨h,?_⟩⟩
  intro S T i l
  have := hallSide u i (by omega)
  have := hallSide v i.turn (by omega)
  have := card_sdiff_add_card_inter S A
  have := card_sdiff_add_card_inter T B
  have b := card_sdiff_add_card_inter A S
  have d := card_sdiff_add_card_inter B T
  rw [inter_comm] at b d
  omega

def rest (G : Graph L R) (Y : Finset R) (S : Finset L) := Y \ nb G Y S

theorem complete (G : Graph L R) (Y : Finset R) (h : S ⊆ X) :
    Indep G X Y S (rest G Y S) := by
  refine ⟨h,sdiff_subset,?_⟩
  intro x a y b g
  exact (mem_sdiff.mp b).2 (mem_filter.mpr ⟨(mem_sdiff.mp b).1,x,a,g⟩)

theorem Indep.contained (i : Indep G X Y A B) : B ⊆ rest G Y A := by
  intro y h
  refine mem_sdiff.mpr ⟨i.right h,?_⟩
  rintro l
  obtain ⟨_,x,p,g⟩ := mem_filter.mp l
  exact i.clear x p y h g

theorem completeSize (G : Graph L R) (Y : Finset R) (A : Finset L) :
    (A.card : ℤ) + (rest G Y A).card = (Y.card : ℤ) + score G Y A := by
  unfold rest score
  rw [card_sdiff_of_subset (nbSub _ _ _)]
  have := card_le_card (nbSub G Y A)
  omega

theorem isRest (h : Stable G X Y r A B) (p : 0 < r) : B = rest G Y A := by
  apply Subset.antisymm h.1.contained
  intro y t
  by_contra bad
  have z := h.2 _ _ (show Indep G X Y A (insert y B) from
    ⟨h.1.left,insert_subset (mem_sdiff.mp t).1 h.1.right,by
      intro x i z j
      rcases mem_insert.mp j with rfl|l
      · exact (complete G Y h.1.left).clear _ i _ t
      exact h.1.clear _ i _ l⟩) (by
        rw [show insert y B \ B = {y} by ext; simp; grind]; simp; omega)
  rw [card_insert_of_notMem bad] at z
  omega

end TopIS
