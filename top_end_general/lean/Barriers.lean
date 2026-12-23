module
public import DeficientBound

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def Hgraph (G : Edges V) (X : Finset V) := (inside G X).filter (Allowed (inside G X))

def Elementary (G : Edges V) (X : Finset V) :=
  HasPM G X ∧ Connected (Hgraph G X) X

def incompatible (G : Edges V) (X : Finset V) (x y : V) :=
  x = y ∨ ¬HasPM G (X \ {x,y})

def rows (G : Edges V) (X : Finset V) (x : V) := insert x (Bset G (X.erase x))

def Barrier (G : Edges V) (X A : Finset V) :=
  A ⊆ X ∧ nu (inside G (X \ A)) + A.card = nu (inside G X)

theorem insideDel (x : V) (X : Finset V) : X \ {x} = X.erase x := by
  ext
  simp
  tauto

theorem maxPM (m : MaxM (inside G X) M) (p : HasPM G X) : PM G X M := by
  obtain ⟨F,f⟩ := p
  obtain ⟨k,r⟩ := insideIff.mp m.toMatch
  exact ⟨k,eq_of_subset_of_card_le r
    (by rw [k.count,m.size,← (pmMax f).size,← f.1.count,f.2])⟩

theorem pmEssential (p : HasPM G X) (v : x ∈ X) : x ∉ Dset G X := by
  intro j
  obtain ⟨_,M,m,o⟩ := mem_filter.mp j
  exact o ((maxPM m p).2.symm ▸ v)

theorem dropMate (m : MaxM (inside G X) M) (i : e ∈ M) (p : x ∈ e) (q : y ∈ e)
    (d : y ≠ x) (s : x ∉ Dset G X) :
    MaxM (inside G (X.erase x)) (M.erase e) ∧ y ∈ Dset G (X.erase x) := by
  have t := (insideIff.mp m.toMatch).2
  obtain ⟨r,b⟩ := eraseMatch m i p
  have c := essential (t (memV.mpr ⟨_,i,p⟩)) s
  have l : MaxM (inside G (X.erase x)) (M.erase e) := ⟨r,by omega⟩
  exact ⟨l,mem_filter.mpr ⟨mem_erase.mpr ⟨d,t (memV.mpr ⟨_,i,q⟩)⟩,_,l,
    eraseVertex m.toMatch i q⟩⟩

theorem bMate (m : MaxM (inside G X) M) (i : e ∈ M) (p : x ∈ e) (q : y ∈ e)
    (d : y ≠ x) (b : x ∈ Bset G X) : y ∈ Dset G X := by
  rw [← deleteBoundary b]
  exact (dropMate m i p q d (mem_sdiff.mp b).2).2

theorem rowBarrier (p : HasPM G X) (v : x ∈ X) : Barrier G X (rows G X x) := by
  have sub := Bsub G (X.erase x)
  refine ⟨insert_subset v (sub.trans (erase_subset _ _)),?_⟩
  unfold rows
  rw [card_insert_of_notMem (fun j => notMem_erase x X (sub j)),
      show X \ insert x (Bset G (X.erase x)) = X.erase x \ Bset G (X.erase x) by
        ext; simp; tauto,← Nat.add_assoc,(stripRows G (X.erase x)).2,
      essential v (pmEssential p v)]

theorem barrierPair (p : HasPM G X) (b : Barrier G X U) (i : x ∈ U) (j : y ∈ U) :
    incompatible G X x y := by
  by_cases d : x = y
  · exact .inl d
  right
  rintro ⟨F,f⟩
  obtain ⟨M,m⟩ := p
  have v := (pmMax m).size
  have t := (pmMax f).size
  have r := m.1.count
  have s := f.1.count
  have sub : ({x,y} : Finset V) ⊆ U := by simp [insert_subset_iff,i,j]
  rw [m.2] at r
  rw [f.2,card_sdiff_of_subset (sub.trans b.1),card_pair d] at s
  have l := deletedLower G (X \ {x,y}) (U \ {x,y})
  rw [show (X \ {x,y}) \ (U \ {x,y}) = X \ U by
    ext a; simp only [mem_sdiff]; grind,card_sdiff_of_subset sub,card_pair d] at l
  have h := card_le_card sub
  rw [card_pair d] at h
  have := b.2
  have := card_le_card b.1
  omega

theorem dIff (p : HasPM G X) (v : x ∈ X) (w : y ∈ X.erase x) :
    y ∈ Dset G (X.erase x) ↔ HasPM G (X \ {x,y}) := by
  have eq : X \ {x,y} = (X.erase x).erase y := by ext; simp; tauto
  rw [eq]
  constructor
  · intro j
    obtain ⟨_,M,m,u⟩ := mem_filter.mp j
    obtain ⟨F,f⟩ := p
    obtain ⟨k,s⟩ := insideIff.mp m.toMatch
    refine ⟨M,k,eq_of_subset_of_card_le (fun _ l => mem_erase.mpr
      ⟨fun e => u (e ▸ l),s l⟩) ?_⟩
    rw [card_erase_of_mem w,card_erase_of_mem v,k.count,m.size]
    have h := essential v (pmEssential ⟨_,f⟩ v)
    have := (pmMax f).size
    have q := f.1.count
    rw [f.2] at q
    omega
  rintro ⟨M,m⟩
  exact mem_filter.mpr ⟨w,_,nearMax m w,by simp [m.2]⟩

theorem allowedRow (p : HasPM G X) (v : x ∈ X) (b : y ∈ rows G X x)
    (a : adj (Hgraph G X) y z) : z ∈ Dset G (X.erase x) := by
  obtain ⟨M,m,h⟩ := (mem_filter.mp a.2).2
  by_cases d : y = x
  · subst y
    exact (dropMate m h (mem_insert_self _ _) (by simp) a.1.symm (pmEssential p v)).2
  have yb := (mem_insert.mp b).resolve_left d
  have zv : z ≠ x := by
    intro e
    subst z
    exact (mem_sdiff.mp yb).2 (dropMate m h (by simp) (mem_insert_self _ _) a.1
      (pmEssential p v)).2
  have xw : x ∈ verts M := by rw [(maxPM m p).2]; exact v
  obtain ⟨f,i,j⟩ := memV.mp xw
  obtain ⟨t,k,l⟩ := exists_mem_ne (by rw [m.two _ i]; decide : 1 < f.card) x
  have q := (dropMate m i j k l (pmEssential p v)).1
  have ne : ({y,z} : Finset V) ≠ f := by
    intro eq
    rw [← eq] at j
    simp [Ne.symm d,zv.symm] at j
  exact bMate q (mem_erase.mpr ⟨ne,h⟩) (mem_insert_self _ _) (by simp) a.1.symm yb

theorem allowedClosed (p : HasPM G X) (v : x ∈ X) :
    Closed (Hgraph G X) X (rows G X x ∪ Dset G (X.erase x)) := by
  refine ⟨union_subset (rowBarrier p v).1 ((filter_subset _ _).trans (erase_subset _ _)),?_⟩
  intro y j z k a
  rcases mem_union.mp j with b|b
  · exact mem_union_right _ (allowedRow p v b a)
  by_cases d : z = x
  · exact mem_union_left _ (mem_insert.mpr (.inl d))
  by_cases t : z ∈ Dset G (X.erase x)
  · exact mem_union_right _ t
  have ag : adj G y z := ⟨a.1,(mem_filter.mp (mem_filter.mp a.2).1).1⟩
  exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨_,b,memNb.mpr ag⟩,mem_erase.mpr ⟨d,k⟩⟩,t⟩))

theorem onComponent (p : HasPM G X) (c : Connected (Hgraph G X) U)
    (sub : U ⊆ X) (i : x ∈ U) (j : y ∈ U) :
    incompatible G X x y ↔ y ∈ rows G X x := by
  have v := sub i
  have b := allowedClosed p v
  let L := rows G X x ∪ Dset G (X.erase x)
  have r : Closed (Hgraph G X) U (U ∩ L) :=
    ⟨inter_subset_left,fun _ a _ t g => mem_inter.mpr ⟨t,b.2 _ (mem_inter.mp a).2 _ (sub t) g⟩⟩
  have e := c.2 _ r ⟨x,mem_inter.mpr ⟨i,mem_union_left _ (mem_insert_self _ _)⟩⟩
  have u : y ∈ L := (mem_inter.mp (e.symm ▸ j : y ∈ U ∩ L)).2
  constructor
  · intro h
    rcases mem_union.mp u with t|t
    · exact t
    exact (h.elim (fun a => (mem_erase.mp (mem_filter.mp t).1).1 a.symm)
      (fun a => a ((dIff p v (mem_filter.mp t).1).mp t))).elim
  exact barrierPair p (rowBarrier p v) (mem_insert_self _ _)

theorem incompatibleTrans (p : HasPM G X) (c : Connected (Hgraph G X) U)
    (sub : U ⊆ X) (i : x ∈ U) (j : y ∈ U) (k : z ∈ U)
    (a : incompatible G X x y) (b : incompatible G X y z) : incompatible G X x z := by
  have a' : incompatible G X y x := by unfold incompatible; rw [pair_comm y x,eq_comm]; exact a
  exact barrierPair p (rowBarrier p (sub j)) ((onComponent p c sub j i).mp a')
    ((onComponent p c sub j k).mp b)


theorem barrierSaturate (p : HasPM G X) (b : Barrier G X U)
    (a : ∀ e ∈ A, e ⊆ U ∧ e.card = 2) (F : Edges V) :
    PM (G ∪ A) X F ↔ PM G X F := by
  obtain ⟨M,m⟩ := p
  have m' : PM (G ∪ A) X M := ⟨m.1.mono subset_union_left,m.2⟩
  have eq : inside (G ∪ A) (X \ U) = inside G (X \ U) := by
    ext e
    simp only [inside,mem_filter,mem_union]
    constructor
    · rintro ⟨h|h,t⟩
      · exact ⟨h,t⟩
      obtain ⟨x,i⟩ := card_pos.mp (by rw [(a e h).2]; decide : 0 < e.card)
      exact ((mem_sdiff.mp (t i)).2 ((a e h).1 i)).elim
    exact fun h => ⟨.inl h.1,h.2⟩
  have bn : Barrier (G ∪ A) X U :=
    ⟨b.1,by rw [eq,b.2,← (pmMax m').size,(pmMax m).size]⟩
  constructor
  · intro f
    refine ⟨⟨?_,f.1.two,f.1.uniq⟩,f.2⟩
    intro e i
    rcases mem_union.mp (f.1.sub i) with j|j
    · exact j
    obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp (f.1.two _ i)
    have l := (a _ j).1
    have xv := l (mem_insert_self _ _)
    have yv := l (show y ∈ ({x,y} : Finset V) by simp)
    have w := (dropMate (pmMax f) i (mem_insert_self _ _) (by simp) d.symm
      (pmEssential ⟨_,m'⟩ (b.1 xv))).2
    exact (((barrierPair ⟨_,m'⟩ bn xv yv).resolve_left d)
      ((dIff ⟨_,m'⟩ (b.1 xv) (mem_filter.mp w).1).mp w)).elim
  exact fun f => ⟨f.1.mono subset_union_left,f.2⟩

theorem elementaryColumns (p : Elementary G X) (v : x ∈ X) :
    X \ rows G X x = Dset G (X.erase x) ∧
    (blocks G (X \ rows G X x)).card = (rows G X x).card ∧
    ∀ S ∈ blocks G (X \ rows G X x), FC G S := by
  have u := p.2.2 _ (allowedClosed p.1 v)
    ⟨x,mem_union_left _ (mem_insert_self _ _)⟩
  have eq : X \ rows G X x = Dset G (X.erase x) := by
    ext y
    constructor
    · intro j
      obtain ⟨a,b⟩ := mem_sdiff.mp j
      exact (mem_union.mp (u.symm ▸ a : y ∈ rows G X x ∪ Dset G (X.erase x))).resolve_left b
    intro j
    obtain ⟨n,k⟩ := mem_erase.mp (mem_filter.mp j).1
    exact mem_sdiff.mpr ⟨k,fun h => (mem_sdiff.mp ((mem_insert.mp h).resolve_left n)).2 j⟩
  rw [eq]
  refine ⟨rfl,?_,fun _ h => gallaiFC (memBlocks.mp h)⟩
  have t := essential v (pmEssential p.1 v)
  obtain ⟨F,f⟩ := p.1
  have h := (pmMax f).size
  have j := f.1.count
  rw [f.2] at j
  unfold rows
  rw [gallaiCount,card_insert_of_notMem (fun l => notMem_erase x X
    (Bsub G (X.erase x) l)),card_erase_of_mem v]
  omega

end General
