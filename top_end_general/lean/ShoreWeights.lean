module
public import Contraction

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {t w : Finset V → ℚ}

theorem crossingProject (g : Simple G) (i : e ∈ boundary G S) (a : V) :
    project S a e = insert a (e ∩ S) :=
  ite_eq_right (crossesOutside (g _ (mem_filter.mp i).1) (mem_filter.mp i).2)

theorem touchingCross (i : e ∈ boundary G S) : e ∈ touching G S := by
  obtain ⟨j,c⟩ := mem_filter.mp i
  refine mem_filter.mpr ⟨j,fun d => ?_⟩
  unfold crosses at c
  rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at c
  contradiction

theorem projectDelete (g : Simple G) (i : e ∈ boundary G S) (u : a ∉ S) :
    S \ project S a e = S \ e := by
  rw [crossingProject g i]
  ext; simp; grind

theorem unproject (g : Simple G) (_u : a ∉ S) (m : PM (contract G S a) (insert a S) M)
    (i : f ∈ M) (j : a ∈ f) : PM G (S \ f) (M.erase f) := by
  have k := m.1.part (erase_subset f M)
  refine ⟨⟨?_,k.two,k.uniq⟩,?_⟩
  · intro d r
    have l : a ∉ d := fun p => eraseVertex m.1 i j (memV.mpr ⟨_,r,p⟩)
    obtain ⟨e,h,rfl⟩ := mem_image.mp (k.sub r)
    rcases incidentCross g h with s|s
    · rw [project,ite_eq_left s]
      exact (mem_filter.mp h).1
    exact (l (by rw [crossingProject g (mem_filter.mpr ⟨(mem_filter.mp h).1,s⟩)]
                 exact mem_insert_self _ _)).elim
  rw [← sdiff_singleton_eq_erase,complementVerts m.1 (singleton_subset_iff.mpr i),m.2]
  simp [verts]
  ext; simp; grind

theorem positiveEdge (h : IntegralPM G X x) (p : Fractional G X (oddFamily X x) t)
    (i : f ∈ G) (j : 0 < t f) : ∃ M, PM G X M ∧ f ∈ M := by
  obtain ⟨M,m,k⟩ := h (fun e => if e = f then 1 else 0) t p
  refine ⟨M,m,by_contra fun l => ?_⟩
  simp [valLP,i,l] at k
  exact j.not_ge k

theorem supportedInterior (g : Simple G) (u : a ∉ S) (p : Fraction G X t)
    (s : S ⊆ X) (z : mass G t S = 1) (h : IntegralPM (contract G S a) (insert a S) a)
    (i : e ∈ boundary G S) (r : 0 < t e) : HasPM G (S \ e) := by
  have j := touchingCross i
  have b : 0 < pushMass G S a t (project S a e) := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun d =>
      if project S a d = project S a e then t d else (0 : ℚ)) ?_ j)
    · simpa using r
    intro d v
    split
    · exact p.1 _ (mem_filter.mp v).1
    exact le_rfl
  obtain ⟨M,m,k⟩ := positiveEdge h (contractFeasible g p s u z) (mem_image_of_mem _ j) b
  rw [← projectDelete g i u]
  exact ⟨_,unproject g u m k (by rw [crossingProject g i]; exact mem_insert_self _ _)⟩

def shoreWeight (a : V) (w l : Finset V → ℚ) (f : Finset V) :=
  if a ∈ f then l f else w f

theorem shorePM (g : Simple G) (u : a ∉ S) (p : Fraction G X t)
    (s : S ⊆ X) (z : mass G t S = 1) (h : IntegralPM (contract G S a) (insert a S) a)
    (w l : Finset V → ℚ) :
    ∃ e ∈ boundary G S, ∃ F, PM G (S \ e) F ∧
      (∑ d ∈ touching G S, t d * shoreWeight a w l (project S a d)) ≤
        (∑ d ∈ F, w d) + l (project S a e) := by
  obtain ⟨M,m,k⟩ := h (shoreWeight a w l) _ (contractFeasible g p s u z)
  rw [projectValue] at k
  obtain ⟨f,i,j⟩ := memV.mp (show a ∈ verts M by rw [m.2]; simp)
  have pm := unproject g u m i j
  rw [← sum_erase_add _ _ i,show shoreWeight a w l f = l f from ite_eq_left j,
    sum_congr rfl (show ∀ d ∈ M.erase f, shoreWeight a w l d = w d from
      fun d r => ite_eq_right fun v => eraseVertex m.1 i j (memV.mpr ⟨_,r,v⟩))] at k
  obtain ⟨e,v,rfl⟩ := mem_image.mp (m.1.sub i)
  have c : e ∈ boundary G S := by
    refine mem_filter.mpr ⟨(mem_filter.mp v).1,(incidentCross g v).resolve_left fun b => ?_⟩
    rw [project,ite_eq_left b] at j
    exact u (b j)
  rw [projectDelete g c u] at pm
  exact ⟨_,c,_,pm,k⟩

def bestValue {I : Type} (D : Finset I) (f : I → ℚ) :=
  if h : D.Nonempty then (D.image f).max' (h.image f) else 0

theorem bestAttain {I : Type} {D : Finset I} (f : I → ℚ) (h : D.Nonempty) :
    ∃ i ∈ D, f i = bestValue D f := by
  rw [bestValue,dite_eq_left h]
  exact mem_image.mp (max'_mem _ _)

theorem bestUpper {I : Type} {D : Finset I} (f : I → ℚ) {i : I} (h : i ∈ D) :
    f i ≤ bestValue D f := by
  rw [bestValue,dite_eq_left (show D.Nonempty from ⟨_,h⟩)]
  exact le_max' _ _ (mem_image_of_mem _ h)

def completions (G : Edges V) (S : Finset V) := G.powerset.filter (PM G S)

theorem memCompletions : M ∈ completions G S ↔ PM G S M :=
  ⟨fun i => (mem_filter.mp i).2,fun m => mem_filter.mpr ⟨mem_powerset.mpr m.1.sub,m⟩⟩

def interiorValue (G : Edges V) (w : Finset V → ℚ) (T f : Finset V) :=
  bestValue (completions G (T \ f)) (fun M => ∑ d ∈ M, w d)

end General
