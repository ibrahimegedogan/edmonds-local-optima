module
public import LowPoints

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

def TrimEnd (L : Edges V) (X : Finset V) (zt : Finset V → ℚ) (x : V)
    (S : Finset V) (s : Finset V → ℚ) :=
  (S = ∅ ∧ s = label zt x) ∨ (x ∈ S ∧ ∃ T ∈ L,
    (S = T ∧ s = along zt T 0) ∨ (S = X \ T ∧ s = nodePoint zt T))

theorem lowCongr (p : IsLow L pot zt h X s) (eq : ∀ S ∈ L, s S = t S) :
    IsLow L pot zt h X t := by
  intro x i
  have v : dz L (label zt x) s = dz L (label zt x) t :=
    sum_congr rfl fun S j => by rw [eq S j]
  rw [adjusted,← v]; exact p _ i

theorem trimEnd (l : Reduced X L a) (d : Dual G X L w pot zt) (hB : HighBranch G L X pot zt h)
    (big : 2*B₀ h < X.card) (i : x ∈ X) :
    ∃ S ⊆ X, S.card ≤ B₀ h ∧ ∃ t, TrimEnd L X zt x S t ∧ IsLow L pot zt h X t := by
  let C := L.filter fun T => x ∉ T ∧ (X \ T).card < B₀ h
  by_cases ex : C.Nonempty
  · obtain ⟨T,p,v⟩ := exists_min_image C card ex
    obtain ⟨u,b,k⟩ := mem_filter.mp p
    refine ⟨X \ T,sdiff_subset,k.le,nodePoint zt T,
      .inr ⟨mem_sdiff.mpr ⟨i,b⟩,T,u,.inr ⟨rfl,rfl⟩⟩,
      coreLow l d hB big (mem_insert_of_mem u) ⟨?_,?_⟩⟩
    · rw [card_sdiff_of_subset (d.1 _ u).1] at k; omega
    intro S q r
    exact le_of_not_gt fun b' => (card_lt_card r).not_ge
      (v S (mem_filter.mpr ⟨q,fun j => b (r.1 j),b'⟩))
  have outside (T) (u : T ∈ L) (b : x ∉ T) : B₀ h ≤ (X \ T).card :=
    le_of_not_gt fun k => ex ⟨T,mem_filter.mpr ⟨u,b,k⟩⟩
  let D := L.filter fun T => x ∈ T ∧ T.card < B₀ h
  by_cases ne : D.Nonempty
  · obtain ⟨T,p,v⟩ := exists_max_image D card ne
    obtain ⟨u,j,k⟩ := mem_filter.mp p
    obtain ⟨P,par,_⟩ := parentUnique l d u
    refine ⟨T,(d.1 _ u).1,k.le,along zt T 0,
      .inr ⟨j,T,u,.inl ⟨rfl,rfl⟩⟩,lowCongr (coreLow l d hB big par.2.1 ⟨?_,?_⟩)
        (fun S q => (parentPoint par q).symm)⟩
    · rcases mem_insert.mp par.2.1 with eq|q
      · rw [eq]; omega
      exact le_of_not_gt fun b => (card_lt_card par.1).not_ge
        (v P (mem_filter.mpr ⟨q,par.1.1 j,b⟩))
    intro S q r
    by_cases b : x ∈ S
    · have sub : S ⊆ T := by
        by_contra no
        have f := (comparableAt l d (mem_insert_of_mem u) (mem_insert_of_mem q) j b).resolve_right no
        exact r.2 (par.2.2 _ (mem_insert_of_mem q) ⟨f,no⟩)
      rw [card_sdiff_of_subset (d.1 _ q).1]
      have := card_le_card sub
      omega
    exact outside S q b
  obtain ⟨S,q,j,least,eq⟩ := labelNode l d i
  refine ⟨∅,empty_subset _,by simp,label zt x,.inl ⟨rfl,rfl⟩,
    lowCongr (coreLow l d hB big q ⟨?_,fun T u r =>
      outside _ u (fun b => r.2 (least _ (mem_insert_of_mem u) b))⟩) (fun _ v => (eq _ v).symm)⟩
  rcases mem_insert.mp q with rfl|u
  · omega
  exact le_of_not_gt fun k => ne ⟨_,mem_filter.mpr ⟨u,j,k⟩⟩

theorem keptLower (d : Dual G X L w pot zt) (p : HasPM G X) (i : x ∈ X)
    (q : IsLow L pot zt h X (label zt x)) : -(h : ℚ) ≤ pot x := by
  obtain ⟨F,f⟩ := p
  obtain ⟨y,e,j⟩ := matePair f.1 (x := x) (by rw [f.2]; exact i)
  have k := q y (f.2.subset (memV.mpr ⟨_,j,by simp⟩))
  rw [adjusted,dzSym,dzLabel d e.1] at k
  linarith [dualEdge d e,(d.2 _ e.2).1]

theorem closedMass (d : Dual G X L w pot zt) (v : tau X L pot zt ≤ h)
    (l : Reduced X L x) (ns : ∀ S, ¬Split G M X S) (q : S ∈ zeroCuts L M) :
    zt S ≤ h/2 := by
  obtain ⟨u,b⟩ := mem_filter.mp q
  obtain ⟨s,o,_⟩ := d.1 S u
  exact le_of_not_gt fun a => ns S ⟨s,o,(l.2 S u).2.1,(l.2 S u).2.2,massTight d u v a,b⟩

def deepCuts (L M : Edges V) (X : Finset V) (h : ℕ) :=
  (zeroCuts L M).filter fun S => B₀ h < S.card ∧ B₀ h < (X \ S).card

theorem shallowCount (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (l : Reduced X L x) (d : Dual G X L w pot zt) (h : ℕ) :
    (zeroCuts L M \ deepCuts L M X h).card ≤ 2*B₀ h := by
  have odd (S) (q : S ∈ L) := And.intro (d.1 S q).1 (d.1 S q).2.1
  let f (S : Finset V) := if S.card ≤ B₀ h then S.card-1 else B₀ h + (X \ S).card-1
  rw [← card_range (2*B₀ h)]
  have bounds (S) (a : S ∈ zeroCuts L M \ deepCuts L M X h) :
      S ∈ L ∧ 3 ≤ S.card ∧ 3 ≤ X.card-S.card ∧ (S.card ≤ B₀ h ∨ X.card-S.card ≤ B₀ h) := by
    obtain ⟨q,b⟩ := mem_sdiff.mp a
    have u := (mem_filter.mp q).1
    obtain ⟨_,z,t⟩ := l.2 _ u
    have s := card_sdiff_of_subset (d.1 S u).1
    have no : ¬(B₀ h < S.card ∧ B₀ h < (X \ S).card) := fun c => b (mem_filter.mpr ⟨q,c⟩)
    exact ⟨u,z,by omega,by omega⟩
  apply card_le_card_of_injOn f
  · intro S a
    obtain ⟨u,_,_,_⟩ := bounds _ a
    apply mem_range.mpr
    unfold f
    rw [card_sdiff_of_subset (d.1 _ u).1]
    split <;> omega
  intro S a T b eq
  obtain ⟨u,_,_,_⟩ := bounds _ a
  obtain ⟨v,_,_,_⟩ := bounds _ b
  unfold f at eq
  rw [card_sdiff_of_subset (d.1 _ u).1,card_sdiff_of_subset (d.1 _ v).1] at eq
  have same : S.card = T.card := by split at eq <;> split at eq <;> omega
  rcases l.1 _ u _ v with s|s|s
  · exact eq_of_subset_of_card_le s same.ge
  · exact (eq_of_subset_of_card_le s same.le).symm
  exact (disjoint_left.mp s (zeroChain m i j r l odd _ (mem_sdiff.mp a).1)
    (zeroChain m i j r l odd _ (mem_sdiff.mp b).1)).elim

end C3
