module
public import PortBounds
public import Edmonds

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {R Z : Finset V}

theorem soleInterior (m : Match G M) (s : S ⊆ verts M) (h : (boundary M S).card = 1)
    (i : e ∈ boundary M S) : PM G (S \ e) (inside M S) :=
  ⟨m.part (filter_subset _ _),interiorVerts (G := M) (X := verts M)
    (fun F f => by
      have k := f.1.count
      rw [f.2,m.count] at k
      rw [eq_of_subset_of_card_le f.1.sub (by omega),h])
    ⟨⟨Subset.rfl,m.two,m.uniq⟩,rfl⟩ s (mem_filter.mp i).1 (mem_filter.mp i).2⟩

theorem copySole (m : Match G M) (s : S ⊆ verts M) (sx : S ⊆ X) (h : (boundary M S).card = 1)
    (i : e ∈ boundary M S) (p : PM G X F) (k : e ∈ boundary F S)
    (l : (boundary F S).card = 1) (ok : ScoreOne G X M) : S.card = 1 := by
  have q := soleInterior m s h i
  have v := soleInterior p.1 (show S ⊆ verts F by
    rw [p.2]; exact sx) l k
  have t := complementVerts p.1 (show inside F S ⊆ F from filter_subset _ _)
  rw [v.2] at t
  have f : PM G X ((F \ inside F S) ∪ inside M S) := by
    refine ⟨(p.1.part sdiff_subset).merge q.1 (by rw [t,q.2]; exact sdiff_disjoint),?_⟩
    rw [joinVerts,t,q.2,sdiff_union_of_subset (sdiff_subset.trans (sx.trans p.2.symm.subset)),p.2]
  have n : e ∉ inside F S := fun j => crossesOutside (m.two _ (mem_filter.mp i).1)
    (mem_filter.mp i).2 (mem_filter.mp j).2
  have z : inside M S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d a
    have eq := ok _ (mem_filter.mp a).1 _ (mem_filter.mp i).1
      ⟨_,f,mem_union_right _ a,mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp k).1,n⟩)⟩
    exact crossesOutside (m.two _ (mem_filter.mp i).1) (mem_filter.mp i).2
      (eq ▸ (mem_filter.mp a).2)
  have b := shoreCount m S
  rw [inter_eq_right.mpr s,z,card_empty,h] at b
  exact b

theorem singletonColumn (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (big : 2 ≤ R.card) (m : PM G (X \ Z) M) (ok : ScoreOne G X M)
    (ns : ∀ S, ¬Split G M X S) (c : U ∈ blocks G (X \ R)) (one : portsIn M Z U = 1) :
    U.card = 1 := by
  have u := (memBlocks.mp c).1.1
  have s := u.trans sdiff_subset
  have t := columnTight p i (show U ∈ blocks G (X \ rows G X x) by rw [← r]; exact c)
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p i
  have rr := (rowBarrier p.1 i).1
  rw [← r] at cnt fc rr
  unfold portsIn at one
  by_cases a : (boundary M U).Nonempty
  · obtain ⟨e,j⟩ := a
    obtain ⟨b,v,y,yu,ag,rfl⟩ := columnExit m.1 (m.2.subset.trans sdiff_subset) c j
    have allowed := elementaryContact p i (r ▸ v) (by rw [← r]; exact u yu) ag
    obtain ⟨F,f,k⟩ := (mem_filter.mp allowed.2).2
    have q := maxPM f p.1
    have pos := card_pos.mpr (show (boundary M U).Nonempty from ⟨_,j⟩)
    have d : Z ∩ U = ∅ := card_eq_zero.mp (by omega)
    have sub : U ⊆ verts M := by rw [m.2]; intro y h; exact mem_sdiff.mpr ⟨s h,
      fun t => notMem_empty y (d ▸ mem_inter.mpr ⟨t,h⟩)⟩
    exact copySole m.1 sub s (by omega) j q (mem_filter.mpr ⟨k,(mem_filter.mp j).2⟩) (t F q) ok
  have o := fcParity (fc U c)
  have le : 3 ≤ (X \ U).card := by
    have sub : R ⊆ X \ U := fun _ j => mem_sdiff.mpr ⟨rr j,fun h => (mem_sdiff.mp (u h)).2 j⟩
    have := card_le_card sub
    obtain ⟨F,q⟩ := p.1
    have eq := q.1.count
    rw [q.2] at eq
    have := card_sdiff_of_subset s
    have := card_le_card s
    omega
  exact by_contra fun n => ns U ⟨s,o,by omega,le,t,not_nonempty_iff_eq_empty.mp a⟩

theorem exhaustedRows (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (big : 2 ≤ R.card) (m : PM G (X \ Z) M) (z : Z ⊆ X) (sz : Z.card = 2)
    (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S)
    (one : (Z ∩ R).card + (inside M R).card = 1) : X.card ≤ 10 := by
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p i
  have rr := (rowBarrier p.1 i).1
  have ub := fivePorts p i m z sz ok
  rw [← r] at cnt fc rr ub
  have eq := portSum m z rr
  rw [sz,one] at eq
  have pos (U) (c : U ∈ blocks G (X \ R)) : 1 ≤ portsIn M Z U := by
    have := oddPort m c (fc U c); omega
  have all := (sum_eq_sum_iff_of_le pos).mp (by simp [cnt]; omega)
  have s := columnPartition G (X \ R) X
  rw [sum_congr rfl (show ∀ U ∈ blocks G (X \ R), (X ∩ U).card = 1 from fun U c => by
    rw [inter_eq_right.mpr ((memBlocks.mp c).1.1.trans sdiff_subset)]
    exact singletonColumn p i r big m ok ns c (all _ c).symm),
    inter_eq_right.mpr sdiff_subset,card_sdiff_of_subset rr] at s
  simp [cnt] at s
  omega

def RowBlock (G M : Edges V) (X Z R U : Finset V) :=
  (R.card = 2 ∨ R.card = 3) ∧ Z ∩ R = ∅ ∧ inside M R = ∅ ∧
  U ∈ blocks G (X \ R) ∧ portsIn M Z U = 3 ∧ 3 ≤ U.card ∧
  (boundary M U).card = R.card ∧
  (∀ T ∈ blocks G (X \ R), T ≠ U → T.card = 1 ∧ T ⊆ Z) ∧
  ∀ a ∈ R, ∃ b ∈ U, adj G a b ∧ {a,b} ∈ M

theorem exceptionalRows (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (big : 2 ≤ R.card) (m : PM G (X \ Z) M) (z : Z ⊆ X) (sz : Z.card = 2)
    (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S) (large : 10 < X.card) :
    ∃ U, RowBlock G M X Z R U := by
  have rr := (rowBarrier p.1 i).1
  obtain ⟨le,alt,un⟩ := elementaryPorts p i m z sz
  rw [← r] at le alt un rr
  have zero : (Z ∩ R).card + (inside M R).card = 0 :=
    by_contra fun n => large.not_ge (exhaustedRows p i r big m z sz ok ns (by omega))
  obtain ⟨ub,U,c,eq,h⟩ := fullRows p i r m z sz ok zero
  have three : portsIn M Z U = 3 := (alt U c).resolve_left (by unfold portsIn; omega)
  have t := portIdentity m ((memBlocks.mp c).1.1.trans sdiff_subset)
  have nz : Z ∩ R = ∅ := card_eq_zero.mp (by omega)
  have no : inside M R = ∅ := card_eq_zero.mp (by omega)
  refine ⟨U,by omega,nz,no,c,three,by omega,eq,?_,?_⟩
  · intro T j n
    have a := (alt T j).resolve_right fun k => n (un T j U c k three)
    have w := singletonColumn p i r big m ok ns j a
    rw [portsIn,h T j n,card_empty] at a
    exact ⟨w,(eq_of_subset_of_card_le inter_subset_right
      (by omega : T.card ≤ (Z ∩ T).card)).symm.subset.trans inter_subset_left⟩
  intro a av
  have v : a ∈ verts M := by
    rw [m.2]; exact mem_sdiff.mpr ⟨rr av,fun l => notMem_empty a (nz ▸ mem_inter.mpr ⟨l,av⟩)⟩
  obtain ⟨b,ag,j⟩ := matePair m.1 v
  have bo : b ∉ R := fun l => (eq_empty_iff_forall_notMem.mp no _)
    (mem_filter.mpr ⟨j,by simp [insert_subset_iff,av,l]⟩)
  have bv := (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,j,show b ∈ ({a,b} : Finset V) by simp⟩))).1
  obtain ⟨T,t,bT⟩ := blockExists G (mem_sdiff.mpr ⟨bv,bo⟩)
  have e : T = U := by
    by_contra n
    have ao : a ∉ T := fun w => (mem_sdiff.mp ((memBlocks.mp t).1.1 w)).2 av
    exact (eq_empty_iff_forall_notMem.mp (h T t n) _) (mem_filter.mpr ⟨j,(pairCross ag.1).mpr (.inr ⟨bT,ao⟩)⟩)
  exact ⟨b,e ▸ bT,ag,j⟩

end General
