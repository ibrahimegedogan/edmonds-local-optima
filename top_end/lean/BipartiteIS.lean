module
public import Pieces

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopIS
variable {L R : Type} {G : Graph L R} {X S A T P W : Finset L} {Y B Q : Finset R} {c r k n : ℕ}

variable [Fintype L] [Fintype R] {F : Edges L R} {x : L} {y : R}

def closure (G : Graph L R) (F : Edges L R) := univ.filter fun x => ∃ i, Reach G F i x

def systemOf (G : Graph L R) (F : Edges L R) : System L where
  paid x := x ∈ rows F
  dep x := (closure G F).filter fun u => ∃ y, (x,y) ∈ F ∧ G u y

omit [Fintype R] in
theorem inU : x ∈ closure G F ↔ ∃ i, Reach G F i x := by simp [closure]

omit [Fintype R] in
theorem reachedRow (h : x ∉ closure G F) : x ∈ rows F := by
  by_contra z
  exact h (inU.mpr ⟨0,.free z⟩)

theorem reachedCol (f : Valid G F) (s : F.card = nu G)
    (h : y ∈ nb G univ (closure G F)) : ∃ x ∈ closure G F, (x,y) ∈ F := by
  obtain ⟨_,u,i,z⟩ := mem_filter.mp h
  obtain ⟨d,t⟩ := inU.mp i
  obtain ⟨v,l,j⟩ := (f.optimal s (d+1)).cover t z (by omega)
  exact ⟨v,inU.mpr ⟨_,j⟩,l⟩

theorem restrictCount (f : Valid G F) (s : F.card = nu G) (W : Finset L) :
    (W \ closure G F).card ≤ (nb G univ W \ nb G univ (closure G F)).card := by
  let J := F.filter fun e => e.1 ∈ W \ closure G F
  have j : Valid G J := f.sub (filter_subset _ _)
  have l : W \ closure G F ⊆ rows J := by
    intro u h
    obtain ⟨y,q⟩ := mem_rows.mp (reachedRow (mem_sdiff.mp h).2)
    exact mem_rows.mpr ⟨_,mem_filter.mpr ⟨q,h⟩⟩
  have r : cols J ⊆ nb G univ W \ nb G univ (closure G F) := by
    intro y h
    obtain ⟨x,i⟩ := mem_cols.mp h
    obtain ⟨e,t⟩ := mem_filter.mp i
    obtain ⟨a,b⟩ := mem_sdiff.mp t
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,a,f.edge e⟩,fun z => ?_⟩
    obtain ⟨u,v,w⟩ := reachedCol f s z
    exact b ((f.right w e) ▸ v)
  exact (card_le_card l).trans ((j.nr.trans j.nc.symm).le.trans (card_le_card r))

theorem restrictIff (f : Valid G F) (s : F.card = nu G) (r : ℕ) :
    ¬Hall G univ univ r ↔ ∃ W ⊆ closure G F, W.card ≤ r ∧ (nb G univ W).card < W.card := by
  constructor
  · intro h
    unfold Hall at h
    push Not at h
    obtain ⟨W,_,l,w⟩ := h
    refine ⟨W ∩ closure G F,inter_subset_right,(card_le_card inter_subset_left).trans l,?_⟩
    have t := restrictCount f s W
    have a := card_sdiff_add_card_inter W (closure G F)
    have b := card_sdiff_add_card_inter (nb G univ W) (nb G univ (closure G F))
    have := card_le_card (show nb G univ (W ∩ closure G F) ⊆ nb G univ W ∩ nb G univ (closure G F)
      from subset_inter (nbMono inter_subset_left) (nbMono inter_subset_right))
    omega
  rintro ⟨W,_,l,w⟩ h
  exact w.not_ge (h W (subset_univ _) l)

theorem deficiency (f : Valid G F) (s : F.card = nu G) :
    (nb G univ (closure G F)).card + (Fintype.card L-F.card) = (closure G F).card := by
  let J := F.filter fun e => e.1 ∈ closure G F
  have j : Valid G J := f.sub (filter_subset _ _)
  have r : cols J = nb G univ (closure G F) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,l⟩ := mem_cols.mp h
      exact mem_filter.mpr ⟨mem_univ _,x,(mem_filter.mp l).2,f.edge (mem_filter.mp l).1⟩
    intro h
    obtain ⟨x,l,v⟩ := reachedCol f s h
    exact mem_cols.mpr ⟨_,mem_filter.mpr ⟨v,l⟩⟩
  have l : rows J = closure G F \ freeL F := by
    ext x
    simp only [mem_rows,J,mem_sdiff,mem_filter,freeL,mem_univ]
    grind
  have t : freeL F ⊆ closure G F := fun _ h => inU.mpr ⟨0,.free (mem_sdiff.mp h).2⟩
  have g := card_sdiff_add_card_eq_card t
  rw [← l,j.nr] at g
  rw [← r,j.nc]
  have := f.fr
  omega

theorem loss (f : Valid G F) (s : F.card = nu G) (b : A ⊆ closure G F) :
    let U := closure G F
    (nb G univ U \ nb G univ (U \ A)).card + cost (systemOf G F) A = A.card := by
  intro U
  let J := F.filter fun e => e.1 ∈ U ∧ e.2 ∉ nb G univ (U \ A)
  have j : Valid G J := f.sub (filter_subset _ _)
  have r : cols J = nb G univ U \ nb G univ (U \ A) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,l⟩ := mem_cols.mp h
      obtain ⟨a,i,z⟩ := mem_filter.mp l
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,i,f.edge a⟩,z⟩
    intro h
    obtain ⟨i,z⟩ := mem_sdiff.mp h
    obtain ⟨x,l,v⟩ := reachedCol f s i
    exact mem_cols.mpr ⟨_,mem_filter.mpr ⟨v,l,z⟩⟩
  have eq : rows J = A.filter (fun x => (systemOf G F).paid x ∧ (systemOf G F).dep x ⊆ A) := by
    ext x
    constructor
    · intro h
      obtain ⟨y,l⟩ := mem_rows.mp h
      obtain ⟨a,i,z⟩ := mem_filter.mp l
      have d (u : L) (h : u ∈ U) (q : G u y) : u ∈ A := by
        by_contra w
        exact z (mem_filter.mpr ⟨mem_univ _,u,mem_sdiff.mpr ⟨h,w⟩,q⟩)
      refine mem_filter.mpr ⟨d x i (f.edge a),row a,?_⟩
      intro u l
      obtain ⟨v,y',e,g⟩ := mem_filter.mp l
      exact d u v ((f.left e a) ▸ g)
    intro h
    obtain ⟨i,t,q⟩ := mem_filter.mp h
    obtain ⟨y,l⟩ := mem_rows.mp t
    refine mem_rows.mpr ⟨y,mem_filter.mpr ⟨l,b i,fun h => ?_⟩⟩
    obtain ⟨_,u,m,g⟩ := mem_filter.mp h
    exact (mem_sdiff.mp m).2 (q (mem_filter.mpr ⟨(mem_sdiff.mp m).1,y,l,g⟩))
  rw [← r,j.nc,← j.nr,eq]
  exact card_filter_add_card_filter_not _

theorem boundaryIff (f : Valid G F) (s : F.card = nu G) (d : F.card < Fintype.card L)
    (b : A ⊆ closure G F) (r : ℕ) :
    let U := closure G F
    ((U \ A).card ≤ r ∧ (nb G univ (U \ A)).card < (U \ A).card) ↔
    U.card-r ≤ A.card ∧ cost (systemOf G F) A ≤ Fintype.card L-F.card-1 := by
  dsimp only
  have a := loss f s b
  dsimp only at a
  have := deficiency f s
  have := card_sdiff_add_card_eq_card b
  have := card_sdiff_add_card_eq_card (show nb G univ (closure G F \ A) ⊆
    nb G univ (closure G F) from nbMono sdiff_subset)
  omega

theorem hallCertificates (f : Valid G F) (s : F.card = nu G) (d : F.card < Fintype.card L)
    (r : ℕ) :
    let U := closure G F
    let D := systemOf G F
    let q := U.card-r
    let k := Fintype.card L-F.card-1
    ¬Hall G univ univ r ↔ ∃ C : Finset (Finset L), (∀ B ∈ C, Piece D U k B) ∧
      C.card ≤ q ∧ q ≤ (C.biUnion id).card ∧ (C.biUnion (bd D)).card ≤ k := by
  intro U D q k
  rw [restrictIff f s,← unionIff]
  constructor
  · rintro ⟨W,l,h⟩
    refine ⟨U \ W,sdiff_subset,(boundaryIff f s d sdiff_subset r).mp ?_⟩
    simpa only [U,Finset.sdiff_sdiff_eq_self l] using h
  rintro ⟨A,l,h⟩
  exact ⟨_,sdiff_subset,(boundaryIff f s d l r).mpr h⟩

end TopIS
