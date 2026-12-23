module
public import Interfaces
public import Witnesses

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

theorem readPerfect {G F : Edges ℕ} {X : Finset ℕ}
    (q : checkM G F = true ∧ nodes F = X) : PM G X F :=
  ⟨readM q.1,(nodesEq F).trans q.2⟩

theorem readHoles {G F : Edges ℕ} {X S : Finset ℕ}
    (q : checkM G F = true ∧ nodes F = X \ S) : PM G (X \ S) F := by
  refine ⟨readM q.1,?_⟩
  rw [nodesEq,q.2]

theorem allowedInPM (p : PM G X F) : F ⊆ Hgraph G X :=
  fun _ j => mem_filter.mpr ⟨(pmMax p).sub j,F,pmMax p,j⟩

theorem rankedConnected (r : V → ℕ) (i : x ∈ X)
    (a : ∀ v ∈ X, v ≠ x → ∃ u ∈ X, r u < r v ∧ adj G v u) : Connected G X := by
  have root (D) (h : Closed G X D) (ne : D.Nonempty) : x ∈ D := by
    obtain ⟨v,j,l⟩ := exists_min_image D r ne
    by_contra bad
    obtain ⟨u,k,d,e⟩ := a v (h.1 j) (fun eq => bad (eq ▸ j))
    exact d.not_ge (l u (h.2 _ j _ k e))
  refine ⟨⟨_,i⟩,fun T h t => Subset.antisymm h.1 ?_⟩
  intro y j
  by_contra b
  exact (mem_sdiff.mp (root _ (closedRest h) ⟨y,mem_sdiff.mpr ⟨j,b⟩⟩)).2 (root _ h t)

theorem checkedElementary {G A B : Edges ℕ} {X : Finset ℕ} (r : ℕ → ℕ) (i : 0 ∈ X)
    (a : checkM G A = true ∧ nodes A = X) (b : checkM G B = true ∧ nodes B = X)
    (path : ∀ v ∈ X, v ≠ 0 → ∃ u ∈ X, r u < r v ∧ ({v,u} : Finset ℕ) ∈ A ∪ B) :
    Elementary G X := by
  refine ⟨⟨A,readPerfect a⟩,rankedConnected r i ?_⟩
  intro v j d
  obtain ⟨u,k,l,e⟩ := path v j d
  have pair : ({v,u} : Finset ℕ) = @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) v {u} := by ext; simp
  rw [pair] at e
  exact ⟨u,k,l,fun t => l.ne (congrArg r t.symm),
    (mem_union.mp e).elim (fun f => allowedInPM (readPerfect a) f)
      (fun f => allowedInPM (readPerfect b) f)⟩

theorem halfRows (p : Elementary G X) (i : x ∈ X) :
    2*(rows G X x).card ≤ X.card := by
  let R := rows G X x
  obtain ⟨_,count,fc⟩ := elementaryColumns p i
  have eq := columnPartition G (X \ R) (X \ R)
  rw [inter_self,card_sdiff_of_subset (rowBarrier p.1 i).1] at eq
  have l := sum_le_sum (s := blocks G (X \ R))
    (f := fun _ => 1) (g := fun U => ((X \ R) ∩ U).card)
    (fun U j => by rw [inter_eq_right.mpr (memBlocks.mp j).1.1]; exact card_pos.mpr (fc U j).1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,eq,R,count] at l
  have := card_le_card (rowBarrier p.1 i).1
  omega

theorem independentRows [dec : DecidableEq V] (p : Elementary G X) (s : S ⊆ X) (i : x ∈ S)
    (size : X.card = 2*S.card) (free : ∀ e ∈ G, ¬ e ⊆ X \ S) : rows G X x = S := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  have b : Barrier G X S := by
    obtain ⟨F,f⟩ := p.1
    obtain ⟨M,m⟩ := maximum (inside G (X \ S))
    have me : M = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro e j
      obtain ⟨k,t⟩ := mem_filter.mp (m.sub j)
      apply free e k
      intro a u
      exact mem_sdiff.mpr (mem_sdiff.mp (t u))
    have cnt := f.1.count
    rw [f.2] at cnt
    refine ⟨s,?_⟩
    rw [← m.size,me,card_empty,← (pmMax f).size]; omega
  have sub : S ⊆ rows G X x := fun _ j =>
    (onComponent p.1 p.2 (Subset.refl _) (s i) (s j)).mp (barrierPair p.1 b i j)
  have := halfRows p (s i)
  exact (eq_of_subset_of_card_le sub (by omega)).symm

theorem readPrice [dec : DecidableEq V] (r : V → ℕ)
    (edges : ∀ e ∈ G, 6 + (if e ∈ W then 1 else 0) ≤ ∑ i ∈ e, r i)
    (sum : (∑ i ∈ X, r i) ≤ 3*X.card + h) : Score G X W h := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  intro F p
  have l := sum_le_sum (s := F) (fun e j => edges e (p.1.sub j))
  rw [verticesSum p.1,p.2,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
    filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one] at l
  rw [← p.2,p.1.count] at sum
  simp only [Nat.cast_id,← p.2] at l
  omega

theorem scoreWitness (v : verts G ⊆ X) (p : PM G X F)
    (w : Match G W) (t : W.card + 1 = F.card) (s : Score G X W h) : Witness G W h := by
  obtain ⟨eq,iff⟩ := maxOn v p
  exact ⟨w,t.trans eq.symm,bestLe (fun A m i => s A ((iff A).mp ⟨m,i⟩))⟩

theorem attained [dec : DecidableEq V] (v : verts G ⊆ X) (p : PM G X F)
    (eq : (F ∩ W).card = h) (s : Score G X W h) : best G (nu G) W = h := by
  cases Subsingleton.elim (show DecidableEq V from fun a b => Classical.propDecidable (a=b)) dec
  obtain ⟨_,iff⟩ := maxOn v p
  refine le_antisymm (bestLe (fun A m i => s A ((iff A).mp ⟨m,i⟩))) ?_
  refine le_trans ?_ (bestGe p.1 ((iff F).mpr p).size W)
  exact eq.ge

end C3
