module
public import AssignmentCount
public import Ports

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {R Z : Finset V}

def portsIn (M : Edges V) (Z U : Finset V) := (Z ∩ U).card + (boundary M U).card

theorem portIdentity (m : PM G (X \ Z) M) (s : U ⊆ X) :
    2*(inside M U).card + portsIn M Z U = U.card := by
  have h := shoreCount m.1 U
  rw [m.2,show (X \ Z) ∩ U = U \ Z by ext; simp; grind] at h
  unfold portsIn
  rw [inter_comm Z]
  have := card_sdiff_add_card_inter U Z
  omega

theorem crossPairIn (g : Simple G) (i : e ∈ boundary G U) :
    ∃ x ∈ U, ∃ y ∉ U, adj G x y ∧ e = {x,y} := by
  obtain ⟨j,c⟩ := mem_filter.mp i
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (g _ j)
  rcases (pairCross n).mp c with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨_,l,_,r,⟨n,j⟩,rfl⟩
  exact ⟨_,l,_,r,adjSym ⟨n,j⟩,pair_comm _ _⟩

theorem columnExit (m : Match G M) (v : verts M ⊆ X) (c : U ∈ blocks G (X \ R))
    (i : e ∈ boundary M U) : ∃ x ∈ R, ∃ y ∈ U, adj G x y ∧ e = {x,y} := by
  obtain ⟨y,h,x,k,a,rfl⟩ := crossPairIn m.two i
  have j : x ∈ X := v (memV.mpr ⟨_,a.2,by simp⟩)
  have l : adj G y x := ⟨a.1,m.sub a.2⟩
  exact ⟨x,by_contra fun n => k ((memBlocks.mp c).1.2 _ h _ (mem_sdiff.mpr ⟨j,n⟩) l),
    _,h,adjSym l,pair_comm _ _⟩

theorem columnSum (m : Match G M) (v : verts M ⊆ X) (R : Finset V) :
    ∑ U ∈ blocks G (X \ R), (boundary M U).card = (boundary M R).card := by
  have eq : (blocks G (X \ R)).biUnion (boundary M) = boundary M R := by
    ext e
    constructor
    · intro i
      obtain ⟨U,c,l⟩ := mem_biUnion.mp i
      obtain ⟨x,r,y,h,a,rfl⟩ := columnExit m v c l
      exact mem_filter.mpr ⟨(mem_filter.mp l).1,(pairCross a.1).mpr
        (.inl ⟨r,(mem_sdiff.mp ((memBlocks.mp c).1.1 h)).2⟩)⟩
    intro i
    obtain ⟨x,r,y,k,a,rfl⟩ := crossPairIn m.two i
    obtain ⟨U,c,h⟩ := blockExists G (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,a.2,by simp⟩),k⟩)
    exact mem_biUnion.mpr ⟨U,c,mem_filter.mpr ⟨a.2,(pairCross a.1).mpr
      (.inr ⟨h,fun t => (mem_sdiff.mp ((memBlocks.mp c).1.1 t)).2 r⟩)⟩⟩
  rw [← eq,card_biUnion]
  intro S s T t d
  apply disjoint_left.mpr
  intro e i j
  obtain ⟨x,r,y,h,a,rfl⟩ := columnExit m v s i
  have k : x ∉ T := fun u => (mem_sdiff.mp ((memBlocks.mp t).1.1 u)).2 r
  have l := (pairCross a.1).mp (mem_filter.mp j).2
  exact d (blockEqual (memBlocks.mp s) (memBlocks.mp t) h
    (l.resolve_left fun p => k p.1).1)

theorem columnPartition (G : Edges V) (X Z : Finset V) :
    ∑ U ∈ blocks G X, (Z ∩ U).card = (Z ∩ X).card := by
  have eq : (blocks G X).biUnion (fun U => Z ∩ U) = Z ∩ X := by
    ext x
    rw [mem_biUnion,mem_inter]
    exact ⟨fun ⟨U,i,j⟩ => ⟨(mem_inter.mp j).1,(memBlocks.mp i).1.1 (mem_inter.mp j).2⟩,
      fun ⟨h,t⟩ => by obtain ⟨U,i,j⟩ := blockExists G t; exact ⟨U,i,mem_inter.mpr ⟨h,j⟩⟩⟩
  rw [← eq,card_biUnion]
  intro S s T t d
  exact disjoint_left.mpr fun _ i j => d (blockEqual (memBlocks.mp s) (memBlocks.mp t)
    (mem_inter.mp i).2 (mem_inter.mp j).2)

theorem portSum (m : PM G (X \ Z) M) (z : Z ⊆ X) (r : R ⊆ X) :
    (∑ U ∈ blocks G (X \ R), portsIn M Z U) +
      2*((Z ∩ R).card + (inside M R).card) = R.card + Z.card := by
  have v := m.2.subset.trans sdiff_subset
  simp only [portsIn,sum_add_distrib,columnPartition,columnSum m.1 v]
  have h := portIdentity m r
  unfold portsIn at h
  rw [show Z ∩ (X \ R) = Z \ R by ext; simp; grind]
  have := card_sdiff_add_card_inter Z R
  omega

theorem oddPort (m : PM G (X \ Z) M) (c : U ∈ blocks G (X \ R)) (fc : FC G U) :
    portsIn M Z U % 2 = 1 := by
  have := portIdentity m ((memBlocks.mp c).1.1.trans sdiff_subset)
  have := fcParity fc
  omega

theorem columnTight (p : Elementary G X) (v : x ∈ X)
    (c : U ∈ blocks G (X \ rows G X x)) : Tight G X U := by
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p v
  intro F f
  have q : PM G (X \ ∅) F := by simpa using f
  have eq := portSum q (empty_subset _) (rowBarrier p.1 v).1
  have pos (T) (i : T ∈ blocks G (X \ rows G X x)) : 1 ≤ portsIn F ∅ T := by
    have := oddPort q i (fc _ i); omega
  have le := sum_le_sum (s := blocks G (X \ rows G X x)) pos
  simp [cnt] at le
  simp only [empty_inter,card_empty] at eq
  have k := sum_eq_sum_iff_of_le pos |>.mp (by simp [cnt]; omega)
  simpa [portsIn] using (k _ c).symm

theorem elementaryPorts (p : Elementary G X) (v : x ∈ X) (m : PM G (X \ Z) M)
    (z : Z ⊆ X) (sz : Z.card = 2) :
    (Z ∩ rows G X x).card + (inside M (rows G X x)).card ≤ 1 ∧
    (∀ U ∈ blocks G (X \ rows G X x), portsIn M Z U = 1 ∨ portsIn M Z U = 3) ∧
    (∀ U ∈ blocks G (X \ rows G X x), ∀ T ∈ blocks G (X \ rows G X x),
      portsIn M Z U = 3 → portsIn M Z T = 3 → U = T) := by
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p v
  let C := blocks G (X \ rows G X x)
  have eq := portSum m z (rowBarrier p.1 v).1
  rw [sz] at eq
  have h := portParity (fun i : C => portsIn M Z i.val) ((Fintype.card_coe C).trans cnt)
    (fun i => oddPort m i.2 (fc _ i.2))
    (e := (Z ∩ rows G X x).card) (f := (inside M (rows G X x)).card)
    (by rw [sum_subtype C (p := (· ∈ C)) (fun _ => Iff.rfl)] at eq; exact eq)
  exact ⟨h.1,fun U i => h.2.1 ⟨U,i⟩,fun U i T j a b =>
    congrArg Subtype.val (h.2.2 ⟨U,i⟩ ⟨T,j⟩ a b)⟩

end General
