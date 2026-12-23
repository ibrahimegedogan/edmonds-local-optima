module
public import OrdinaryGrid

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

theorem gridAdd (h : i ∈ I) (t : j ∈ J)
    (e : adj (brickReduction A p) (posV i) (negV j))
    (m : HasPM (brickReduction A p) (grid (I.erase i) (J.erase j))) :
    HasPM (brickReduction A p) (grid I J) := by
  obtain ⟨M,w⟩ := m
  exact ⟨_,pmInsert (M := M) e (by simp [grid,h]) (by simp [grid,t]) (by rwa [gridDelete])⟩

theorem availableChosen (l : 1 ≤ p) (b : p ≤ a) (s : I ⊆ range (redN a))
    (c : redN a ≤ I.card+2) : ∃ i ∈ chosen a p, i ∈ I := by
  have d : (range (redN a) \ I).card ≤ 2 := by
    rw [card_sdiff_of_subset s,card_range]; omega
  obtain ⟨i,h,n⟩ := chooseSurvivor l d id Function.injective_id a
  have t := (highRange (chosenHigh b h)).2
  exact ⟨_,h,by by_contra u; exact n (mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le t.le),u⟩)⟩

theorem removeExtra (s : I ⊆ range (redN a)) : I.erase (ord a) ⊆ range (ord a) := by
  intro i t
  obtain ⟨n,j⟩ := mem_erase.mp t
  exact mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp (s j))) n)

theorem balancedFill (l : 1 ≤ p) (b : p ≤ a) (s : I ⊆ range (redN a))
    (t : J ⊆ range (redN a)) (e : I.card = J.card) (c : redN a ≤ I.card+2) :
    HasPM (brickReduction A p) (grid I J) := by
  obtain ⟨i,hi,u⟩ := availableChosen l b s c
  obtain ⟨j,hj,v⟩ := availableChosen l b t (by omega)
  have ni := (highRange (chosenHigh b hi)).2.ne
  have nj := (highRange (chosenHigh b hj)).2.ne
  have core (D E) (d : D ⊆ range (ord a)) (f : E ⊆ range (ord a)) (eq : D.card = E.card)
      (r : redN a ≤ D.card+4) : HasPM (brickReduction A p) (grid D E) := by
    apply ordinaryFill b d f eq
    have h := card_le_card (inter_subset_right : D ∩ lows a ⊆ lows a)
    have k := card_le_card (inter_subset_right : E ∩ lows a ⊆ lows a)
    rw [show (lows a).card = dim a from card_range _] at h k
    unfold redN ord at r
    omega
  by_cases x : ord a ∈ I
  · apply gridAdd x v (allRows b le_rfl hj)
    by_cases y : ord a ∈ J
    · have w := mem_erase.mpr ⟨Ne.symm nj,y⟩
      have z := mem_erase.mpr ⟨ni,u⟩
      apply gridAdd z w (allCols b hi le_rfl)
      apply core _ _ ((erase_subset _ _).trans (removeExtra s))
        (removeExtra ((erase_subset _ _).trans t))
      · rw [card_erase_of_mem z,card_erase_of_mem w,card_erase_of_mem x,card_erase_of_mem v,e]
      rw [card_erase_of_mem z,card_erase_of_mem x]
      omega
    have f := removeExtra t
    rw [erase_eq_of_notMem y] at f
    apply core _ _ (removeExtra s) ((erase_subset _ _).trans f)
    · rw [card_erase_of_mem x,card_erase_of_mem v,e]
    rw [card_erase_of_mem x]
    omega
  have d := removeExtra s
  rw [erase_eq_of_notMem x] at d
  by_cases y : ord a ∈ J
  · apply gridAdd u y (allCols b hi le_rfl)
    apply core _ _ ((erase_subset _ _).trans d) (removeExtra t)
    · rw [card_erase_of_mem u,card_erase_of_mem y,e]
    rw [card_erase_of_mem u]
    omega
  have f := removeExtra t
  rw [erase_eq_of_notMem y] at f
  exact core _ _ d f e (by omega)

theorem bonusIndex (a p : ℕ) : dim a ∈ chosen a p ∧ dim a+1 ∈ chosen a p := by
  simp [chosen,lows]

theorem redBonus (A : Fin a → Fin a → Bool) (p) :
    adj (brickReduction A p) (posV (dim a)) (posV (dim a+1)) ∧
    adj (brickReduction A p) (negV (dim a)) (negV (dim a+1)) := by
  have x : dim a ≤ ord a := by unfold ord; omega
  have y : dim a+1 ≤ ord a := by unfold ord; omega
  have d : posV (dim a) ≠ posV (dim a+1) := by simp
  have n : negV (dim a) ≠ negV (dim a+1) := by simp
  exact ⟨⟨d,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff,x,y],card_pair d⟩,.inl rfl⟩⟩,
    ⟨n,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff,x,y],card_pair n⟩,.inr (.inl rfl)⟩⟩⟩

theorem gridTwo (a i j r s : ℕ) :
    (redX a \ {posV i,posV j}) \ {negV r,negV s} =
    grid (range (redN a) \ {i,j}) (range (redN a) \ {r,s}) := by
  ext x
  obtain ⟨t,b⟩ := x
  cases b
  · change negV t ∈ _ ↔ negV t ∈ _
    simp [grid,redN,Nat.lt_succ_iff]
  change posV t ∈ _ ↔ posV t ∈ _
  simp [grid,redN,Nat.lt_succ_iff]

theorem redBicritical (l : 1 ≤ p) (b : p ≤ a) : Bicritical (brickReduction A p) (redX a) := by
  let U := range (redN a)
  have two (i j r s : ℕ) (t : i ≤ ord a) (w : j ≤ ord a) (x : r ≤ ord a) (y : s ≤ ord a)
      (d : i ≠ j) (e : r ≠ s) :
      HasPM (brickReduction A p) ((redX a \ {posV i,posV j}) \ {negV r,negV s}) := by
    have h (u v) (a1 : u ≤ ord a) (a2 : v ≤ ord a) (z : u ≠ v) :
        (U \ {u,v}).card = U.card-2 := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff,U,redN,Nat.lt_succ_iff,a1,a2]),card_pair z]
    rw [gridTwo]
    apply balancedFill l b sdiff_subset sdiff_subset
    · rw [h i j t w d,h r s x y e]
    rw [h i j t w d,show U.card = redN a from card_range _]
    omega
  have one (i j) (t : i ≤ ord a) (w : j ≤ ord a) :
      HasPM (brickReduction A p) (redX a \ {posV i,negV j}) := by
    change HasPM _ (grid U U \ _)
    rw [gridDelete]
    have x : i ∈ U := mem_range.mpr (Nat.lt_succ_of_le t)
    have y : j ∈ U := mem_range.mpr (Nat.lt_succ_of_le w)
    apply balancedFill l b (erase_subset _ _) (erase_subset _ _)
    · rw [card_erase_of_mem x,card_erase_of_mem y]
    rw [card_erase_of_mem x,show U.card = redN a from card_range _]
    omega
  have x : dim a ≤ ord a := by unfold ord; omega
  have y : dim a+1 ≤ ord a := by unfold ord; omega
  intro u h v t n
  rcases redCases h with ⟨i,s,rfl⟩|⟨i,s,rfl⟩ <;> rcases redCases t with ⟨j,r,rfl⟩|⟨j,r,rfl⟩
  · obtain ⟨M,m⟩ := two i j _ _ s r x y (fun z => n (by rw [z])) (by omega)
    exact ⟨_,pmInsert (redBonus A p).2 (by simp [x]) (by simp [y]) m⟩
  · exact one _ _ s r
  · rw [pair_comm]; exact one _ _ r s
  obtain ⟨M,m⟩ := two _ _ i j x y s r (by omega) (fun z => n (by rw [z]))
  rw [sdiff_right_comm] at m
  exact ⟨_,pmInsert (redBonus A p).1 (by simp [x]) (by simp [y]) m⟩

theorem reductionBrick (l : 1 ≤ p) (b : p ≤ a) :
    Brick (brickReduction A p) (redX a) :=
  ⟨redSimple _ _,redSupport _ _,balancedFill l b (Subset.refl _) (Subset.refl _) rfl
    (by rw [card_range]; omega),redThree l b,redBicritical l b⟩

theorem redNumber (l : 1 ≤ p) (b : p ≤ a) : nu (brickReduction A p) = redN a := by
  have h := (perfectNumber (redSupport A p) (reductionBrick l b).2.2.1).1
  rw [redOrder] at h
  omega

end C3
