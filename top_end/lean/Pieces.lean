module
public import Candidates

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopIS
variable {L R : Type} {G : Graph L R} {X S A T P W : Finset L} {Y B Q : Finset R} {c r k n : ℕ}

structure System (L : Type) where
  paid : L → Prop
  dep : L → Finset L

variable {D : System L} {U H B₀ : Finset L} {x : L} {q : ℕ}

def bd (D : System L) (B : Finset L) :=
  B.filter fun x => ¬(D.paid x ∧ D.dep x ⊆ B)

def cost (D : System L) (B : Finset L) := (bd D B).card

theorem boundarySub (D : System L) (A B : Finset L) :
    cost D (A ∩ B) + cost D (A ∪ B) ≤ cost D A + cost D B := by
  let good (T : Finset L) := T.filter fun i => D.paid i ∧ D.dep i ⊆ T
  have eq (T) : (good T).card + cost D T = T.card :=
    card_filter_add_card_filter_not _
  have i : good A ∩ good B ⊆ good (A ∩ B) := by
    intro x h
    obtain ⟨u,v⟩ := mem_inter.mp h
    obtain ⟨l,p,s⟩ := mem_filter.mp u
    obtain ⟨r,_,t⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨l,r⟩,p,subset_inter s t⟩
  have j : good A ∪ good B ⊆ good (A ∪ B) := by
    intro x h
    rcases mem_union.mp h with v|v <;> obtain ⟨l,p,s⟩ := mem_filter.mp v
    · exact mem_filter.mpr ⟨mem_union_left _ l,p,s.trans subset_union_left⟩
    exact mem_filter.mpr ⟨mem_union_right _ l,p,s.trans subset_union_right⟩
  have := card_le_card i
  have := card_le_card j
  have := card_union_add_card_inter (good A) (good B)
  have := card_union_add_card_inter A B
  have := eq (A ∪ B)
  have := eq (A ∩ B)
  have := eq A
  have := eq B
  omega

structure Largest (D : System L) (U A B : Finset L) : Prop where
  req : A ⊆ B
  sub : B ⊆ U
  opt : ∀ T, A ⊆ T → T ⊆ U → cost D B ≤ cost D T
  big : ∀ T, A ⊆ T → T ⊆ U → cost D T = cost D B → T ⊆ B

theorem largest (D : System L) (h : A ⊆ U) : ∃! B, Largest D U A B := by
  let s := U.powerset.filter fun T => A ⊆ T
  have mem (T) : T ∈ s ↔ A ⊆ T ∧ T ⊆ U := by simp [s,and_comm]
  obtain ⟨T,t,l⟩ := exists_min_image s (cost D) ⟨A,(mem A).mpr ⟨Subset.rfl,h⟩⟩
  obtain ⟨B,b,k⟩ := exists_max_image (s.filter fun K => cost D K = cost D T)
    card ⟨_,mem_filter.mpr ⟨t,rfl⟩⟩
  obtain ⟨z,e⟩ := mem_filter.mp b
  obtain ⟨i,j⟩ := (mem B).mp z
  have opt : Largest D U A B := by
    refine ⟨i,j,fun C a c => e.trans_le (l C ((mem C).mpr ⟨a,c⟩)),?_⟩
    intro C a c r
    have w := (mem (B ∪ C)).mpr ⟨i.trans subset_union_left,union_subset j c⟩
    have := l _ w
    have := l _ ((mem (B ∩ C)).mpr ⟨subset_inter i a,inter_subset_left.trans j⟩)
    have := boundarySub D B C
    exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left
      (k (B ∪ C) (mem_filter.mpr ⟨w,by omega⟩))).symm.subset
  refine ⟨B,opt,fun C v => ?_⟩
  have r := le_antisymm (opt.opt C v.req v.sub) (v.opt B i j)
  exact Subset.antisymm (opt.big C v.req v.sub r.symm) (v.big B i j r)

theorem strictBranch (l : Largest D U A B₀) (h : x ∈ bd D B₀) (p : D.paid x)
    (n : Largest D U (B₀ ∪ D.dep x) T) : cost D B₀ < cost D T := by
  have g := l.req.trans (subset_union_left.trans n.req)
  apply lt_of_le_of_ne (l.opt _ g n.sub)
  exact fun e => (mem_filter.mp h).2 ⟨p,subset_union_right.trans
    (n.req.trans (l.big _ g n.sub e.symm))⟩

inductive Piece (D : System L) (U : Finset L) (k : ℕ) : Finset L → Prop
| seed {x : L} {B : Finset L} : x ∈ U → Largest D U {x} B → cost D B ≤ k → Piece D U k B
| grow {C B : Finset L} {x : L} : Piece D U k C → x ∈ bd D C → D.paid x →
    Largest D U (C ∪ D.dep x) B → cost D B ≤ k → Piece D U k B

theorem pieceSpec (b : Piece D U k B₀) : B₀ ⊆ U ∧ cost D B₀ ≤ k := by
  cases b with
  | seed _ v w => exact ⟨v.sub,w⟩
  | grow _ _ _ v w => exact ⟨v.sub,w⟩

theorem insideBest (sub : H ⊆ U) (low : cost D H ≤ k)
    (maxi : ∀ T, H ⊆ T → T ⊆ U → cost D T ≤ k → T ⊆ H)
    (l : Largest D U A B₀) (a : A ⊆ H) : B₀ ⊆ H := by
  have := l.opt _ (subset_inter a l.req) (inter_subset_left.trans sub)
  have := boundarySub D H B₀
  exact subset_union_right.trans (maxi _ subset_union_left (union_subset sub l.sub) (by omega))

theorem growInside {A B : Finset L} (sub : H ⊆ U) (low : cost D H ≤ k)
    (maxi : ∀ T, H ⊆ T → T ⊆ U → cost D T ≤ k → T ⊆ H)
    (l : Largest D U A B) (a : A ⊆ H) (z : x ∈ B) (p : Piece D U k B) :
    ∃ C, Piece D U k C ∧ x ∈ C ∧ bd D C ⊆ bd D H := by
  have b := insideBest sub low maxi l a
  by_cases t : bd D B ⊆ bd D H
  · exact ⟨B,p,z,t⟩
  obtain ⟨y,v,w⟩ := not_subset.mp t
  have j := b (mem_filter.mp v).1
  have d : D.paid y ∧ D.dep y ⊆ H := by
    by_contra u
    exact w (mem_filter.mpr ⟨j,u⟩)
  have n := union_subset b d.2
  obtain ⟨T,f,_⟩ := largest D (n.trans sub)
  have bound := (f.opt H n sub).trans low
  have step := strictBranch l v d.1 f
  exact growInside sub low maxi f n (f.req (mem_union_left _ z)) (.grow p v d.1 f bound)
termination_by k - cost D B

theorem boundaryUnion (D : System L) (C : Finset (Finset L)) :
    bd D (C.biUnion id) ⊆ C.biUnion (bd D) := by
  intro x h
  obtain ⟨j,n⟩ := mem_filter.mp h
  obtain ⟨T,t,z⟩ := mem_biUnion.mp j
  exact mem_biUnion.mpr ⟨T,t,mem_filter.mpr ⟨z,fun v =>
    n ⟨v.1,v.2.trans (fun _ i => mem_biUnion.mpr ⟨T,t,i⟩)⟩⟩⟩

theorem unionIff (D : System L) (U : Finset L) (q k : ℕ) :
    (∃ H ⊆ U, q ≤ H.card ∧ cost D H ≤ k) ↔
    ∃ C : Finset (Finset L), (∀ B ∈ C, Piece D U k B) ∧ C.card ≤ q ∧
      q ≤ (C.biUnion id).card ∧ (C.biUnion (bd D)).card ≤ k := by
  constructor
  · rintro ⟨A,a,e,c⟩
    let s := U.powerset.filter fun T => cost D T ≤ k
    obtain ⟨H,h,t⟩ := exists_max_image s card ⟨A,mem_filter.mpr ⟨mem_powerset.mpr a,c⟩⟩
    have big := e.trans (t A (mem_filter.mpr ⟨mem_powerset.mpr a,c⟩))
    obtain ⟨l,w⟩ := mem_filter.mp h
    have sub := mem_powerset.mp l
    have maxi (T) (b : H ⊆ T) (r : T ⊆ U) (p : cost D T ≤ k) : T ⊆ H :=
      (eq_of_subset_of_card_le b (t _ (mem_filter.mpr ⟨mem_powerset.mpr r,p⟩))).symm.subset
    obtain ⟨W,i,j⟩ := exists_subset_card_eq big
    have ex (x) (l : x ∈ W) : ∃ B, Piece D U k B ∧ x ∈ B ∧ bd D B ⊆ bd D H := by
      have n := singleton_subset_iff.mpr (i l)
      obtain ⟨B,f,_⟩ := largest D (n.trans sub)
      exact growInside sub w maxi f n (f.req (mem_singleton_self x))
        (.seed (sub (i l)) f ((f.opt H n sub).trans w))
    choose! g hg using ex
    refine ⟨W.image g,?_,card_image_le.trans_eq j,?_,?_⟩
    · intro B m
      obtain ⟨x,l,rfl⟩ := mem_image.mp m
      exact (hg x l).1
    · exact j.symm.le.trans (card_le_card fun x m =>
        mem_biUnion.mpr ⟨_,mem_image_of_mem g m,(hg x m).2.1⟩)
    apply le_trans _ w
    apply card_le_card
    intro x m
    obtain ⟨B,n,b⟩ := mem_biUnion.mp m
    obtain ⟨y,l,rfl⟩ := mem_image.mp n
    exact (hg y l).2.2 b
  rintro ⟨C,p,_,l,z⟩
  refine ⟨_,?_,l,(card_le_card (boundaryUnion D C)).trans z⟩
  intro x m
  obtain ⟨B,n,h⟩ := mem_biUnion.mp m
  exact (pieceSpec (p _ n)).1 h

end TopIS
