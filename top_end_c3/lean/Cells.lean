module
public import FullProjection

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

def Tracks (M : Edges V) (S : Finset V) :=
  ∀ e ∈ M, ∀ x ∈ e, x ∈ S → e ⊆ S

theorem tracksPM (m : Match G M) (t : Tracks M S) (s : S ⊆ verts M) :
    PM G S (inside M S) := by
  refine ⟨insidePart m _,Subset.antisymm (insideVerts _ _) ?_⟩
  intro x i
  obtain ⟨e,j,k⟩ := memV.mp (s i)
  exact memV.mpr ⟨_,mem_filter.mpr ⟨j,t _ j _ k i⟩,k⟩

theorem twoEndpoints (p : e.card = 2) (i : x ∈ e) (j : y ∈ e) (n : x ≠ y) :
    ({x,y} : Finset V) = e :=
  eq_of_subset_of_card_le (by simp [insert_subset_iff,i,j]) (by rw [p,card_pair n])

theorem trackOutside (m : Match G M) (i : e ∈ M) (n : e ∉ boundary M S)
    (j : x ∈ e) (t : x ∈ S) : e ⊆ S := by
  intro y l
  by_contra b
  have d : x ≠ y := fun a => b (a ▸ t)
  apply n
  exact mem_filter.mpr ⟨i,twoEndpoints (m.two _ i) j l d ▸ (pairCross d).mpr (.inl ⟨t,b⟩)⟩

def cell (C : Edges V) (Uj : Finset V → Finset V) (R J : Finset V) :=
  R.filter fun x => x ∈ Uj J ∧ ∀ K ∈ C, K ≠ J → x ∉ Uj K

theorem cellApart (j : J ∈ C) (n : J ≠ K) :
    Disjoint (cell C Uj R J) (cell C Uj R K) :=
  disjoint_left.mpr fun _ i k => (mem_filter.mp k).2.2 J j n (mem_filter.mp i).2.1

theorem cellTracks (t : ∀ J ∈ C, Tracks M (Uj J)) (j : J ∈ C) :
    Tracks M (cell C Uj (verts M) J) := by
  intro e i x l b y k
  obtain ⟨_,u,w⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨memV.mpr ⟨_,i,k⟩,t _ j _ i _ l u k,
    fun K a n p => w K a n (t _ a _ i _ k p l)⟩

theorem tailTracks (t : ∀ J ∈ C, Tracks M (Uj J)) :
    Tracks M (verts M \ C.biUnion Uj) := by
  intro e i x l b y k
  refine mem_sdiff.mpr ⟨memV.mpr ⟨_,i,k⟩,?_⟩
  intro h
  obtain ⟨J,j,r⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp b).2 (mem_biUnion.mpr ⟨J,j,t _ j _ i _ k r l⟩)

def foot (J : Finset V) (P : Edges V) := J ∪ P.biUnion id

def loss (M : Edges V) (U : Finset V) := U \ verts (inside M U)

theorem lossPM (m : Match G M) (U : Finset V) : PM G (U \ loss M U) (inside M U) :=
  ⟨insidePart m _,(Finset.sdiff_sdiff_eq_self (insideVerts _ _)).symm⟩

theorem normalTrack (m : Match G M) (q : Q ∈ blocks G Y)
    (d : Disjoint (loss M (J ∪ Y)) Q) (i : e ∈ M) (t : x ∈ e) (l : x ∈ Q) :
    e ⊆ J ∪ Q := by
  have u := (memBlocks.mp q).1.1 l
  have a : x ∈ verts (inside M (J ∪ Y)) := by
    by_contra b
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨mem_union_right _ u,b⟩) l
  obtain ⟨f,b,r⟩ := memV.mp a
  have eq := m.uniq i (mem_filter.mp b).1 t r
  subst f
  intro y s
  by_cases k : y ∈ J
  · exact mem_union_left _ k
  apply mem_union_right
  by_cases n : x = y
  · exact n ▸ l
  exact (memBlocks.mp q).1.2 _ l _ ((mem_union.mp ((mem_filter.mp b).2 s)).resolve_left k)
    ⟨n,(twoEndpoints (m.two _ i) t s n).symm ▸ m.sub i⟩

def clearPockets (G M : Edges V) (J Y : Finset V) (C : Edges V) :=
  blocks G Y \ specialPockets G J Y (loss M (J ∪ Y)) C ∅

theorem clearProperties (i : Q ∈ clearPockets G M J Y C) :
    Q ∈ blocks G Y ∧ Disjoint (loss M (J ∪ Y)) Q ∧ ∀ K ∈ C, K ≠ J → Disjoint K Q := by
  obtain ⟨q,n⟩ := mem_sdiff.mp i
  refine ⟨q,?_,?_⟩
  · by_contra b
    exact n (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨q,b⟩)))
  intro K k d
  by_contra b
  exact n (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨q,K,mem_erase.mpr ⟨d,k⟩,b⟩)))

theorem footEdge (m : Match G M) (i : e ∈ boundary M (foot J (clearPockets G M J Y C))) :
    (∃ x ∈ e, x ∈ J) ∧ ¬e ⊆ J := by
  obtain ⟨l,t⟩ := mem_filter.mp i
  have no := crossesOutside (m.two _ l) t
  refine ⟨?_,fun a => no (a.trans subset_union_left)⟩
  obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp (m.two _ l)
  have hit : ∃ z ∈ ({x,y} : Finset V), z ∈ foot J (clearPockets G M J Y C) := by
    rcases (pairCross d).mp t with a|a
    · exact ⟨x,by simp,a.1⟩
    exact ⟨y,by simp,a.1⟩
  obtain ⟨z,u,b⟩ := hit
  rcases mem_union.mp b with a|a
  · exact ⟨_,u,a⟩
  obtain ⟨Q,q,p⟩ := mem_biUnion.mp a
  obtain ⟨r,s,_⟩ := clearProperties q
  exact (no ((normalTrack m r s l u p).trans (union_subset_union (Subset.refl _)
    (fun _ j => mem_biUnion.mpr ⟨_,q,j⟩)))).elim

theorem matchHits (m : Match G M) (sub : B ⊆ M) (hit : ∀ e ∈ B, ∃ x ∈ e, x ∈ S) :
    B.card ≤ S.card := by
  choose x u v using hit
  rw [← card_attach (s := B)]
  exact card_le_card_of_injOn (fun e => x e.val e.2) (fun e _ => v _ e.2)
    fun e _ f _ t => by dsimp only at t; exact Subtype.ext (m.uniq (sub e.2) (sub f.2) (u _ e.2) (t.symm ▸ u _ f.2))

end C3
