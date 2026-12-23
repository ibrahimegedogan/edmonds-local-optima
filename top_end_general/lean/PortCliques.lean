module
public import PocketCompatibility

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Q Y D : Finset V} {P H C : Edges V} {u v : V}

def portSet (G : Edges V) (J Q : Finset V) := J.filter fun a => Contact G a Q
def clique (S : Finset V) := S.powersetCard 2
def augment (G : Edges V) (J : Finset V) (C : Edges V) :=
  C.biUnion fun Q => clique (portSet G J Q)
def filled (G : Edges V) (J : Finset V) (C : Edges V) := inside (G ∪ augment G J C) J

theorem joinPM (p : PM G S M) (q : PM G T F) (d : Disjoint S T) : PM G (S ∪ T) (M ∪ F) :=
  ⟨p.1.merge q.1 (by rw [p.2,q.2]; exact d),by rw [joinVerts,p.2,q.2]⟩

theorem liftAllowed (p : Elementary G J) (s : J ⊆ X) (sub : G ⊆ P) (t : HasPM G (X \ J)) :
    HasPM P X ∧ Connected (Hgraph P X) J := by
  obtain ⟨F,f⟩ := t
  have l (M) (m : PM G J M) : PM P X (F ∪ M) := by
    have a := joinPM f m sdiff_disjoint
    rw [sdiff_union_of_subset s] at a
    exact ⟨a.1.mono sub,a.2⟩
  obtain ⟨M,m⟩ := p.1
  refine ⟨⟨_,l M m⟩,p.2.1,?_⟩
  intro U h ne
  apply p.2.2 U ⟨h.1,?_⟩ ne
  intro x i y j k
  obtain ⟨A,a,t⟩ := (mem_filter.mp k.2).2
  exact h.2 _ i _ j ⟨k.1,allowedPM (l A (maxPM a p.1)) (mem_union_right _ t)⟩

theorem pocketCrossPM (d : Disjoint X Q) (i : a ∈ X) (j : b ∈ X)
    (u : x ∈ Q) (v : y ∈ Q) (ax : adj G a x) (by' : adj G b y) (sub : G ⊆ P)
    (p : HasPM P (X \ {a,b})) (q : HasPM G (Q \ {x,y})) (n : a ≠ b) (k : x ≠ y) :
    ∃ M, PM P (X ∪ Q) M ∧ {a,x} ∈ M := by
  obtain ⟨M,m⟩ := p
  obtain ⟨F,f⟩ := q
  have t := joinPM m (show PM P _ F from ⟨f.1.mono sub,f.2⟩)
    ((d.mono_left sdiff_subset).mono_right sdiff_subset)
  have a0 := disjoint_left.mp d i
  have b0 := disjoint_left.mp d j
  have x0 := disjoint_left.mp d.symm u
  have y0 := disjoint_left.mp d.symm v
  rw [show (X \ {a,b}) ∪ (Q \ {x,y}) = ((X ∪ Q) \ {a,x}) \ {b,y} by ext; simp; grind] at t
  have t' := pmInsert (show adj P b y from ⟨by'.1,sub by'.2⟩)
    (by simp; grind) (by simp; grind) t
  exact ⟨_,pmInsert ⟨ax.1,sub ax.2⟩ (mem_union_left _ i) (mem_union_right _ u) t',mem_insert_self _ _⟩

theorem onePortClass (p : Elementary G J) (s : J ⊆ X) (sub : G ⊆ P)
    (t : HasPM G (X \ J)) (d : Disjoint X Q) (q : HasPM G Q) (c : Connected G Q)
    (h : Accessible G J Q)
    (cl : ∀ M, PM P (X ∪ Q) M → boundary M J = ∅) (i : a ∈ portSet G J Q) :
    portSet G J Q ⊆ rows P X a := by
  obtain ⟨pm,conn⟩ := liftAllowed p s sub t
  intro b j
  by_contra n
  obtain ⟨av,x,xq,ax⟩ := mem_filter.mp i
  obtain ⟨bv,y,yq,by'⟩ := mem_filter.mp j
  have ne : a ≠ b := by rintro rfl; exact n (mem_insert_self _ _)
  let S := J ∩ rows P X a
  let T := J \ S
  have as' : a ∈ S := mem_inter.mpr ⟨av,mem_insert_self _ _⟩
  have bt : b ∈ T := mem_sdiff.mpr ⟨bv,fun l => n (mem_inter.mp l).2⟩
  obtain ⟨z,k,w,l,zw,r⟩ := neighborBridge q c h (d.mono_left s) av bv ne
    (show S ⊆ J from inter_subset_left) (show T ⊆ J from sdiff_subset)
    (by unfold T; intro u v; simp; tauto)
    ⟨x,mem_filter.mpr ⟨xq,a,as',ax⟩⟩ ⟨y,mem_filter.mpr ⟨yq,b,bt,by'⟩⟩
  obtain ⟨zq,u,us,uz⟩ := mem_filter.mp k
  obtain ⟨wq,v,vt,vw⟩ := mem_filter.mp l
  obtain ⟨uj,ur⟩ := mem_inter.mp us
  obtain ⟨vj,vo⟩ := mem_sdiff.mp vt
  have no : ¬incompatible P X u v := fun e => vo (mem_inter.mpr ⟨vj,
    (onComponent pm conn s av vj).mp (incompatibleTrans pm conn s av uj vj
      ((onComponent pm conn s av uj).mpr ur) e)⟩)
  obtain ⟨M,m,g⟩ := pocketCrossPM d (s uj) (s vj) zq wq uz vw sub
    (by_contra fun k => no (.inr k)) r (fun e => no (.inl e)) zw
  exact (eq_empty_iff_forall_notMem.mp (cl M m) _) (mem_filter.mpr ⟨g,
    (pairCross uz.1).mpr (.inl ⟨uj,fun h => disjoint_left.mp d (s h) zq⟩)⟩)

theorem portSaturation (p : Elementary G J) (s : J ⊆ X) (sub : G ⊆ P)
    (t : HasPM G (X \ J)) (d : Disjoint X Q) (q : HasPM G Q) (c : Connected G Q)
    (h : Accessible G J Q)
    (cl : ∀ M, PM P (X ∪ Q) M → boundary M J = ∅) (m : PM (P ∪ clique (portSet G J Q)) X M) :
    PM P X M := by
  by_cases ne : (portSet G J Q).Nonempty
  · obtain ⟨a,i⟩ := ne
    have pm := (liftAllowed p s sub t).1
    have r := onePortClass p s sub t d q c h cl i
    exact (barrierSaturate pm (rowBarrier pm (s (mem_filter.mp i).1)) (fun e k =>
      ⟨(mem_powersetCard.mp k).1.trans r,(mem_powersetCard.mp k).2⟩) M).mp m
  have eq : clique (portSet G J Q) = ∅ := by
    rw [not_nonempty_iff_eq_empty.mp ne]; simp [clique]
  rw [eq,union_empty] at m
  exact m

theorem removePockets (p : Elementary G J) (d : Disjoint J Y) (pm : HasPM G Y)
    (reach : Accessible G J Y) (s : C ⊆ blocks G Y) (sub : G ⊆ P)
    (inv : ∀ F, PM P (J ∪ verts C) F → boundary F J = ∅ ∧ inside F J ⊆ G)
    (m : PM (P ∪ augment G J C) J M) : PM G J M := by
  induction C using Finset.induction_on generalizing P with
  | empty =>
    have a : PM P (J ∪ verts ∅) M := by simpa [verts,augment] using m
    have t := (inv M a).2
    exact ⟨⟨fun _ i => t (mem_filter.mpr ⟨i,fun _ j => m.2.subset (memV.mpr ⟨_,i,j⟩)⟩),
      m.1.two,m.1.uniq⟩,m.2⟩
  | @insert Q C n ih =>
    have j := s (mem_insert_self _ _)
    have k := (subset_insert _ _).trans s
    have u := (subColumns k).1
    obtain ⟨q,h⟩ := pocketReach pm reach j
    let X := J ∪ verts C
    have xq : Disjoint X Q := by
      apply disjoint_union_left.mpr
      refine ⟨d.mono_right (memBlocks.mp j).1.1,disjoint_left.mpr ?_⟩
      intro z a b
      obtain ⟨U,i,l⟩ := memV.mp a
      exact n (blockEqual (memBlocks.mp (k i)) (memBlocks.mp j) l b ▸ i)
    have eq : J ∪ verts (insert Q C) = X ∪ Q := by
      simp only [verts,X,biUnion_insert,id_eq]; ext; simp only [mem_union]; tauto
    rw [eq] at inv
    have rest : HasPM G (X \ J) := by
      obtain ⟨F,f⟩ := pm
      have b := d.mono_right u.1
      rw [show X \ J = verts C by ext; simp [X]; have := disjoint_left.mp b; grind]
      exact pmClosed f u
    let H := P ∪ clique (portSet G J Q)
    have a : PM (H ∪ augment G J C) J M := by
      unfold augment at m ⊢; rw [biUnion_insert,← union_assoc] at m; exact m
    apply ih k (sub.trans subset_union_left) _ a
    intro F f
    have w := portSaturation p subset_union_left sub rest xq q (memBlocks.mp j).2 h
      (fun _ t => (inv _ t).1) f
    obtain ⟨B,b⟩ := q
    have l := inv _ (joinPM w ⟨b.1.mono sub,b.2⟩ xq)
    exact ⟨eq_empty_iff_forall_notMem.mpr fun e i => (eq_empty_iff_forall_notMem.mp l.1 e)
      (mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp i).1,(mem_filter.mp i).2⟩),
      (filter_subset_filter _ (subset_union_left : F ⊆ F ∪ B)).trans l.2⟩

end General
