module
public import LiftPatterns

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y Q Z D : Finset V} {P H C W : Edges V}

theorem trialExact (t : Trial G A) : ∃ M, good G M ∧ M.filter (Allowed G) = A := by
  obtain ⟨a,s,h,b⟩ := t
  obtain ⟨F,q⟩ := maximum (available (forb G) (verts A))
  obtain ⟨B,r,u⟩ := exists_subset_card_eq (s := F) (n := nu G - (A.card+1))
    (by rw [q.size]; omega)
  obtain ⟨f,d⟩ := availableIff.mp (q.part r)
  have g : Match G A := a.mono (filter_subset _ _)
  have m := (f.mono (show forb G ⊆ G from filter_subset _ _)).merge g d
  have eq : (B ∪ A).filter (Allowed G) = A := by
    ext e
    constructor
    · intro i
      obtain ⟨j,l⟩ := mem_filter.mp i
      exact (mem_union.mp j).resolve_left fun k => (mem_filter.mp (f.sub k)).2 l
    exact fun i => mem_filter.mpr ⟨mem_union_right _ i,(mem_filter.mp (a.sub i)).2⟩
  refine ⟨_,⟨m,by rw [card_union_of_disjoint (disjointEdges f d),u]; omega,?_⟩,eq⟩
  apply (pairScore _ _).mpr
  intro N n e i z j l k
  exact h _ (eq.subset (mem_filter.mpr ⟨i,_,n,l⟩)) _ (eq.subset (mem_filter.mpr ⟨j,_,n,k⟩))
    (maxQuery.mpr ⟨_,n,by simp [insert_subset_iff,l,k]⟩)

theorem localTwo (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (w : good G M) (a : 2 ≤ (M.filter (Allowed G)).card)
    (s : verts (M.filter (Allowed G)) ⊆ J) :
    2*(inside M (J ∪ Y)).card + 2 = (J ∪ Y).card := by
  let U := J ∪ Y
  have dis : Disjoint J Y := disjoint_sdiff.mono_right h.sub
  obtain ⟨F,f⟩ := (ordinaryElementary v c).1
  obtain ⟨L,l⟩ := h.pm
  have ev := pmEven (show HasPM G U from ⟨_,joinPM f l dis⟩)
  have t := h.bound M w.1
  rw [card_sdiff_of_subset (show inside M (J ∪ Y) ⊆ M from filter_subset _ _)] at t
  have m := insidePart w.1 U
  have b := card_le_card (insideVerts M U)
  rw [m.count] at b
  have ne : 2*(inside M U).card ≠ U.card := by
    intro eq
    have p : PM G U (inside M U) :=
      ⟨m,eq_of_subset_of_card_le (insideVerts _ _) (by rw [m.count,eq])⟩
    obtain ⟨N,n,k⟩ := extendSaturated v
      (union_subset (ordinaryClosed v c).1 (h.sub.trans sdiff_subset)) (fun _ t => exteriorFull h t) p
    have sub : M.filter (Allowed G) ⊆ N ∩ M := by
      intro e i
      have j := (mem_filter.mp i).1
      exact mem_inter.mpr ⟨k (mem_filter.mpr ⟨j,fun _ u => mem_union_left _
        (s (memV.mpr ⟨_,i,u⟩))⟩),j⟩
    have := (card_le_card sub).trans ((bestGe n.toMatch n.size M).trans w.2.2)
    omega
  have := w.2.1
  unfold U at *
  omega

theorem exteriorCounts (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (w : good G M) (a : 2 ≤ (M.filter (Allowed G)).card)
    (s : verts (M.filter (Allowed G)) ⊆ J) :
    (boundary M (J ∪ Y)).card ≤ 2 ∧
    ((X \ (J ∪ Y)) \ verts M).card = (X.card - 2*nu G) + (boundary M (J ∪ Y)).card := by
  have t := localTwo v c h w a s
  have u := shoreCount w.1 (J ∪ Y)
  have sub := union_subset (ordinaryClosed v c).1 (h.sub.trans sdiff_subset)
  have mv := (vmono w.1.sub).trans v
  have b := card_le_card (inter_subset_right : verts M ∩ (J ∪ Y) ⊆ J ∪ Y)
  have eq : (X \ (J ∪ Y)) \ verts M = X \ ((J ∪ Y) ∪ verts M) := by ext; simp; tauto
  rw [eq,card_sdiff_of_subset (union_subset sub mv)]
  have g := card_union_add_card_inter (J ∪ Y) (verts M)
  rw [inter_comm,w.1.count] at g
  obtain ⟨N,n⟩ := maximum G
  have le := card_le_card ((vmono n.sub).trans v)
  rw [n.count,n.size] at le
  have := w.2.1
  omega

def tailFits (G : Edges V) (U Z : Finset V) :=
  nu G ≤ nu (available (forb G) (U \ Z)) + U.card / 2

def OrdinaryTest (G : Edges V) (X J : Finset V) :=
  ∃ x ∈ J, ∃ D, rootBlock G X J x D ∧
    ∃ Z ∈ (J ∪ D.erase x).powersetCard 2,
      tailFits G (J ∪ D.erase x) Z ∧ pocketTable G J (D.erase x) Z

theorem ordinaryForward (g : Simple G) (v : verts G ⊆ X)
    (c : J ∈ blocks (supported G) (Cset G X)) (t : Trial G A)
    (a : 2 ≤ A.card) (s : verts A ⊆ J) : OrdinaryTest G X J := by
  obtain ⟨M,w,eq⟩ := trialExact t
  rw [← eq] at a s
  obtain ⟨x,i⟩ := (memBlocks.mp c).2.1
  obtain ⟨D,d,h⟩ := chooseExterior g v c i
  let Y := D.erase x
  let U := J ∪ Y
  let B := inside M U
  let Z := U \ verts B
  have b := insidePart w.1 U
  have sub : B ⊆ M := filter_subset _ _
  have k : 2*B.card+2 = U.card := localTwo v c h w a s
  have u : verts B ⊆ U := insideVerts _ _
  have sz : Z.card = 2 := by unfold Z; rw [card_sdiff_of_subset u,b.count]; change U.card - 2*B.card = 2; omega
  have z : U \ Z = verts B := by unfold Z; ext; simp; grind
  have keep (e) (j : e ∈ M) (l : Allowed G e) : e ⊆ J :=
    fun _ p => s (memV.mpr ⟨_,mem_filter.mpr ⟨j,l⟩,p⟩)
  refine ⟨_,i,_,d,Z,mem_powersetCard.mpr ⟨sdiff_subset,sz⟩,?_,?_⟩
  · have r := w.1.part (show M \ B ⊆ M from sdiff_subset)
    have f : Match (forb G) (M \ B) := by
      refine ⟨?_,r.two,r.uniq⟩
      intro e j
      obtain ⟨q,l⟩ := mem_sdiff.mp j
      exact mem_filter.mpr ⟨w.1.sub q,fun o =>
        l (mem_filter.mpr ⟨q,(keep e q o).trans subset_union_left⟩)⟩
    have le := (availableIff.mpr ⟨f,w.1.separate sdiff_subset sub sdiff_disjoint⟩).le
    rw [card_sdiff_of_subset sub] at le
    change nu G ≤ nu (available (forb G) (U \ Z)) + U.card / 2
    rw [z]
    have := w.2.1
    omega
  apply pocketForward g v c h (show Z ⊆ U from sdiff_subset) sz (M := B)
  refine ⟨⟨b,z.symm⟩,fun e j => keep e (sub j),?_,?_⟩
  · rintro e j f l ⟨F,p,ef,ff⟩
    obtain ⟨N,n,q⟩ := extendSaturated v (ordinaryClosed v c).1 (fun _ r => ordinaryPM v c r)
      ((filledPM v c h).mp p)
    exact (pairScore _ _).mp w.2.2 N n _ (sub (mem_filter.mp j).1) _ (sub (mem_filter.mp l).1)
      (q ef) (q ff)
  apply a.trans
  apply card_le_card
  intro e j
  obtain ⟨l,q⟩ := mem_filter.mp j
  have r := keep e l q
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨l,r.trans subset_union_left⟩,r⟩,q⟩

theorem ordinaryBackward (g : Simple G) (v : verts G ⊆ X)
    (c : J ∈ blocks (supported G) (Cset G X)) (t : OrdinaryTest G X J) :
    ∃ M, good G M := by
  obtain ⟨x,i,D,q,Z,k,fit,table⟩ := t
  obtain ⟨L,l,h⟩ := chooseExterior g v c i
  have eq := blockEqual (memBlocks.mp q.1) (memBlocks.mp l.1) q.2 l.2
  subst L
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp k
  obtain ⟨M,m,a⟩ := pocketBackward g v c h sub sz table
  let U := J ∪ D.erase x
  have ct : (U \ Z).card = 2*M.card := m.2 ▸ m.1.count
  rw [card_sdiff_of_subset sub,sz] at ct
  change U.card - 2 = 2*M.card at ct
  have z : 2 ≤ U.card := sz ▸ card_le_card sub
  have le := m.1.le
  have ne : M.card ≠ nu G := by
    intro e
    have p := exteriorFull h (show MaxM G M from ⟨m.1,e⟩)
    have r := p.1.count
    rw [p.2] at r
    have o := card_le_card (show inside M U ⊆ M from filter_subset _ _)
    change U.card = 2*(inside M U).card at r
    omega
  obtain ⟨F,f⟩ := maximum (available (forb G) (U \ Z))
  change nu G ≤ nu (available (forb G) (U \ Z)) + U.card / 2 at fit
  obtain ⟨B,r,u⟩ := exists_subset_card_eq (s := F) (n := nu G - (M.card+1))
    (by rw [f.size]; omega)
  obtain ⟨b,d⟩ := availableIff.mp (f.part r)
  have dis : Disjoint (verts B) (verts M) := by rw [m.2]; exact d
  refine ⟨_,(b.mono (filter_subset _ _)).merge m.1 dis,by
    rw [card_union_of_disjoint (disjointEdges b dis),u]; omega,?_⟩
  apply (pairScore _ _).mpr
  intro N n e j f k l r
  have one (e) (j : e ∈ B ∪ M) (k : e ∈ N) : e ∈ M :=
    (mem_union.mp j).resolve_left fun p => (mem_filter.mp (b.sub p)).2 ⟨_,n,k⟩
  exact a N n _ (one e j l) _ (one f k r) l r



def DeficientTest (G : Edges V) (X : Finset V) :=
  let R := Dset G X ∪ Bset G X
  R.card ≤ 4632 ∧ ∃ A ∈ (inside (supported G) R).powerset, 2 ≤ A.card ∧ Trial G A

def BoundedRegions (G : Edges V) (X : Finset V) :=
  Trial G ∅ ∨ (∃ e ∈ supported G, Trial G {e}) ∨ DeficientTest G X ∨
    ∃ J ∈ blocks (supported G) (Cset G X), OrdinaryTest G X J

theorem boundedRegionsIff (g : Simple G) (v : verts G ⊆ X) (cut : X.card - 2*nu G ≤ 64) :
    Regions G X ↔ BoundedRegions G X := by
  constructor
  · rintro (t|⟨e,t⟩|⟨A,t,k,s⟩|⟨J,c,A,t,k,s⟩)
    · exact .inl t
    · exact .inr (.inl ⟨_,t.1.sub (mem_singleton_self _),t⟩)
    · obtain ⟨_,w⟩ := trialTo t
      exact .inr (.inr (.inl ⟨deficientBounded v w cut,A,mem_powerset.mpr
        (fun _ j => mem_filter.mpr ⟨t.1.sub j,fun _ l => s (memV.mpr ⟨_,j,l⟩)⟩),k,t⟩))
    exact .inr (.inr (.inr ⟨_,c,ordinaryForward g v c t k s⟩))
  intro h
  apply (localize v).mp
  rcases h with t|⟨_,_,t⟩|⟨_,_,_,_,t⟩|⟨_,c,t⟩
  · exact trialTo t
  · exact trialTo t
  · exact trialTo t
  exact ordinaryBackward g v c t

theorem betaViaBounded (s : Simple G) (v : verts G ⊆ X) (c : Capped G X K 1)
    (l : 2 ≤ nu G) (b : ℕ) :
    beta G (nu G - 2) ≤ b ↔ nu G = 2 ∨ nu G ≤ b ∨ (nu G - 1 ≤ b ∧
      K.card - 2*nu G ≤ 64 ∧ BoundedRegions (trim G X K) K) := by
  have sub : trim G X K ⊆ G := filter_subset _ _
  have u : verts (trim G X K) ⊆ K := by
    intro x i
    obtain ⟨e,t,p⟩ := memV.mp i
    obtain ⟨q,r⟩ := mem_filter.mp t
    exact by_contra fun n => disjoint_left.mp r p
      (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,q,p⟩),n⟩)
  rw [betaViaRegions s v c l b]
  by_cases h : K.card - 2*nu G ≤ 64
  · rw [boundedRegionsIff (fun _ i => s _ (sub i)) u (by rw [capNu s c]; exact h)]
  simp [h]

end General
