module
public import GroupLifting

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

def rest (G M C : Edges V) (Uj : Finset V → Finset V) := M \ locked G M C Uj
def zone (G M C : Edges V) (Uj : Finset V → Finset V) (J : Finset V) :=
  cell C (activeFoot G M C Uj) (verts (rest G M C Uj)) J

theorem coreZone (c : C ⊆ ordinary G X) (j : J ∈ C)
    (a : x ∈ verts (rest G M C Uj)) (b : x ∈ J) : x ∈ zone G M C Uj J :=
  mem_filter.mpr ⟨a,mem_union_left _ b,fun _ k n =>
    disjoint_left.mp (footAvoid c j k (Ne.symm n)) b⟩

theorem footSub (G M C : Edges V) (Uj : Finset V → Finset V) (J : Finset V) :
    activeFoot G M C Uj J ⊆ J ∪ Uj J := by
  apply union_subset_union (Subset.refl _)
  intro x i
  obtain ⟨Q,q,t⟩ := mem_biUnion.mp i
  exact (memBlocks.mp (clearProperties q).1).1.1 t

theorem zoneSub (G M C : Edges V) (Uj : Finset V → Finset V) (J : Finset V) :
    zone G M C Uj J ⊆ J ∪ Uj J := fun _ i => footSub _ _ _ _ _ (mem_filter.mp i).2.1

theorem zoneTracks (m : Match G M) (j : J ∈ C) :
    Tracks (rest G M C Uj) (zone G M C Uj J) := cellTracks (fun _ k => restTracks m k) j

theorem zoneEdge (m : Match G M) (j : J ∈ C)
    (a : x ∈ zone G M C Uj J) (i : e ∈ M) (l : x ∈ e) :
    e ∈ rest G M C Uj ∧ e ⊆ zone G M C Uj J := by
  obtain ⟨f,b,t⟩ := memV.mp (mem_filter.mp a).1
  have eq := m.uniq i (mem_sdiff.mp b).1 l t
  subst f
  exact ⟨b,zoneTracks m j _ b _ l a⟩

theorem remainingPaid (m : Match G M) (i : e ∈ rest G M C Uj)
    (p : Allowed G e) : ∃ K ∈ C, e ⊆ K := by
  obtain ⟨l,n⟩ := mem_sdiff.mp i
  by_contra! no
  exact n (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨l,mem_filter.mpr ⟨m.sub l,p⟩⟩,no⟩))

theorem zoneGroup (v : verts G ⊆ X) (m : Match G M) (c : C ⊆ ordinary G X)
    (j : J ∈ C) (u : Exterior G X J (Uj J)) (q : Q ∈ blocks G (Uj J)) :
    let R := zone G M C Uj J
    let D := usedPorts (inside M (J ∪ Uj J)) J Q
    if Q ∈ clearPockets G M J (Uj J) C then
      D ⊆ R ∧ HasPM (touching (forb G) (Q ∩ R)) ((Q ∩ R) ∪ D)
    else Q ∩ R = ∅ ∧ Disjoint D R := by
  intro R D
  have d : Disjoint J Q := (disjoint_sdiff.mono_right u.sub).mono_right (memBlocks.mp q).1.1
  split
  next normal =>
    have h := clearProperties normal
    have ports (x) (i : x ∈ D) : x ∈ R ∧ x ∈ verts (touching M (Q ∩ R)) := by
      obtain ⟨b,a⟩ := mem_inter.mp i
      obtain ⟨e,k,l⟩ := memV.mp b
      obtain ⟨y,r,t⟩ := not_disjoint_iff.mp (mem_filter.mp k).2
      have me := (mem_filter.mp (mem_filter.mp k).1).1
      have ze := normalContact v m c j u normal me l a r t
      have z := coreZone c j (memV.mpr ⟨_,ze,l⟩) a
      exact ⟨z,memV.mpr ⟨_,mem_filter.mpr ⟨me,not_disjoint_iff.mpr
        ⟨_,r,mem_inter.mpr ⟨t,zoneTracks m j _ ze _ l z r⟩⟩⟩,l⟩⟩
    let L := touching M (Q ∩ R)
    have info (e) (i : e ∈ L) : e ∈ forb G ∧ e ⊆ R ∧ e ⊆ J ∪ Q := by
      obtain ⟨l,b⟩ := mem_filter.mp i
      obtain ⟨x,t,r⟩ := not_disjoint_iff.mp b
      obtain ⟨a,s⟩ := mem_inter.mp r
      obtain ⟨z,k⟩ := zoneEdge m j s l t
      refine ⟨mem_filter.mpr ⟨m.sub l,?_⟩,k,normalTrack m q h.2.1 l t a⟩
      intro p
      obtain ⟨K,f,g⟩ := remainingPaid m z p
      by_cases n : K = J
      · exact disjoint_left.mp d (n ▸ g t) a
      exact disjoint_left.mp (h.2.2 _ f n) (g t) a
    have w := m.part (touchSubset M (Q ∩ R))
    refine ⟨fun _ i => (ports _ i).1,L,⟨fun e i =>
      mem_filter.mpr ⟨(info e i).1,(mem_filter.mp i).2⟩,w.two,w.uniq⟩,?_⟩
    ext x
    constructor
    · intro i
      obtain ⟨e,k,l⟩ := memV.mp i
      rcases mem_union.mp ((info _ k).2.2 l) with a|a
      · exact mem_union_right _ (mem_inter.mpr ⟨memV.mpr ⟨_,mem_filter.mpr
          ⟨mem_filter.mpr ⟨(mem_filter.mp k).1,(info _ k).2.1.trans (zoneSub _ _ _ _ _)⟩,
          fun p => (mem_filter.mp k).2 (p.mono_right inter_subset_left)⟩,l⟩,a⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨a,(info _ k).2.1 l⟩)
    intro i
    rcases mem_union.mp i with a|a
    · obtain ⟨e,k,l⟩ := memV.mp (mem_filter.mp (mem_inter.mp a).2).1
      exact memV.mpr ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp k).1,not_disjoint_iff.mpr ⟨_,l,a⟩⟩,l⟩
    exact (ports _ a).2
  next bad =>
    have no : Disjoint Q R := by
      apply disjoint_left.mpr
      intro x a b
      have r := (mem_union.mp (mem_filter.mp b).2.1).resolve_left (disjoint_right.mp d a)
      obtain ⟨K,k,l⟩ := mem_biUnion.mp r
      have eq := blockEqual (memBlocks.mp q) (memBlocks.mp (clearProperties k).1) a l
      exact bad (eq.symm ▸ k)
    refine ⟨disjoint_iff_inter_eq_empty.mp no,disjoint_left.mpr ?_⟩
    intro x a b
    obtain ⟨e,k,l⟩ := memV.mp (mem_inter.mp a).1
    obtain ⟨y,r,t⟩ := not_disjoint_iff.mp (mem_filter.mp k).2
    exact disjoint_left.mp no t ((zoneEdge m j b (mem_filter.mp (mem_filter.mp k).1).1 l).2 r)

end C3
