module
public import RowPrices
public import Interfaces

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {R : Finset V}

def B₀ (h : ℕ) := (3*h+2)*(2*h+2)
def width (h : ℕ) := 20*(B₀ h + 2)*(h+1)
def D₀ (h : ℕ) := (width h)^2 + 2*(2*h+2)^2

theorem widthsAtTwo : B₀ 2 = 48 ∧ width 2 = 3000 ∧ D₀ 2 = 9000072 := by decide

theorem copyContact (m : Match G M) (s : S ⊆ verts M) (sx : S ⊆ X) (one : (boundary M S).card = 1)
    (i : e ∈ boundary M S) (p : PM G X F) (k : e ∈ boundary F S)
    (l : (boundary F S).card = 1) (ok : Score G X M h) : S.card + 1 ≤ 2*h := by
  have q := soleInterior m s one i
  have v := soleInterior p.1 (show S ⊆ verts F by
    rw [p.2]; exact sx) l k
  have t := complementVerts p.1 (show inside F S ⊆ F from filter_subset _ _)
  rw [v.2] at t
  have f : PM G X ((F \ inside F S) ∪ inside M S) := by
    refine ⟨(p.1.part sdiff_subset).merge q.1 (by rw [t,q.2]; exact sdiff_disjoint),?_⟩
    rw [joinVerts,t,q.2,sdiff_union_of_subset (sdiff_subset.trans (sx.trans p.2.symm.subset)),p.2]
  have n : e ∉ inside F S := fun j => crossesOutside (m.two _ (mem_filter.mp i).1)
    (mem_filter.mp i).2 (mem_filter.mp j).2
  have no : e ∉ inside M S := fun j => crossesOutside (m.two _ (mem_filter.mp i).1)
    (mem_filter.mp i).2 (mem_filter.mp j).2
  have sub : insert e (inside M S) ⊆ ((F \ inside F S) ∪ inside M S) ∩ M :=
    insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp k).1,n⟩),
      (mem_filter.mp i).1⟩) (subset_inter subset_union_right (filter_subset _ _))
  have a := (card_le_card sub).trans (ok _ f)
  rw [card_insert_of_notMem no] at a
  have b := shoreCount m S
  rw [inter_eq_right.mpr s,one] at b
  omega

theorem smallColumn (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (pos : 1 ≤ h) (big : 2 ≤ R.card) (m : PM G (X \ Z) M) (ok : Score G X M h)
    (ns : ∀ S, ¬Split G M X S) (c : U ∈ blocks G (X \ R)) (one : portsIn M Z U = 1) :
    U.card + 1 ≤ 2*h := by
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
    exact copyContact m.1 sub s (by omega) j q (mem_filter.mpr ⟨k,(mem_filter.mp j).2⟩) (t F q) ok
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
  by_contra bad
  exact ns U ⟨s,o,by omega,le,t,not_nonempty_iff_eq_empty.mp a⟩


theorem outsideBound (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (m : PM G (X \ Z) M) (z : Z ⊆ X) (sz : Z.card = 2) (pos : 1 ≤ h)
    (ok : Score G X M h) (ns : ∀ S, ¬Split G M X S) :
    ∃ U ∈ blocks G (X \ R), (X \ U).card < B₀ h := by
  obtain ⟨_,cnt,_⟩ := elementaryColumns p i
  have rr := (rowBarrier p.1 i).1
  have ub := rowBound p i m sz ok
  have parts := elementaryPorts p i m z sz
  rw [← r] at cnt rr ub parts
  let C := blocks G (X \ R)
  have non : C.Nonempty := card_pos.mp (cnt.trans_gt (card_pos.mpr
    (show R.Nonempty from ⟨x,by rw [r]; simp [rows]⟩)))
  have ex : ∃ U ∈ C, ∀ T ∈ C, T ≠ U → T.card ≤ 2*h := by
    by_cases big : 2 ≤ R.card
    · by_cases a : ∃ U ∈ C, portsIn M Z U = 3
      · obtain ⟨U,u,d⟩ := a
        refine ⟨U,u,fun T t ne => ?_⟩
        have one := (parts.2.1 _ t).resolve_right (fun b => ne (parts.2.2 _ t _ u b d))
        have := smallColumn p i r pos big m ok ns t one
        omega
      obtain ⟨U,u⟩ := non
      refine ⟨U,u,fun T t _ => ?_⟩
      have one := (parts.2.1 _ t).resolve_right (fun b => a ⟨T,t,b⟩)
      have := smallColumn p i r pos big m ok ns t one
      omega
    obtain ⟨U,u⟩ := non
    have le : C.card ≤ 1 := cnt.le.trans (by omega)
    exact ⟨U,u,fun T t d => (d (card_le_one.mp le T t U u)).elim⟩
  obtain ⟨U,u,l⟩ := ex
  refine ⟨U,u,?_⟩
  have total : ∑ T ∈ C, T.card = (X \ R).card := by
    have eq := columnPartition G (X \ R) (X \ R)
    rw [inter_self] at eq
    exact (sum_congr rfl (fun T t => congrArg card
      (inter_eq_right.mpr (memBlocks.mp t).1.1).symm)).trans eq
  have est : ∑ T ∈ C.erase U, T.card ≤ ∑ _T ∈ C.erase U, 2*h :=
    sum_le_sum fun T j => l _ (mem_erase.mp j).2 (mem_erase.mp j).1
  have count : C.card = R.card := cnt
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem u,count] at est
  rw [← add_sum_erase C card u,card_sdiff_of_subset rr] at total
  rw [card_sdiff_of_subset ((memBlocks.mp u).1.1.trans sdiff_subset)]
  have b := Nat.mul_le_mul_right (2*h) (show R.card-1 ≤ 3*h+2 by omega)
  rw [B₀,Nat.mul_add (3*h+2)]
  omega

theorem largeColumn (p : Elementary G X) (i : x ∈ X)
    (m : PM G (X \ Z) M) (z : Z ⊆ X) (sz : Z.card = 2) (pos : 1 ≤ h)
    (ok : Score G X M h) (ns : ∀ S, ¬Split G M X S) (big : 2*B₀ h < X.card) :
    ∃! U, U ∈ blocks G (X \ rows G X x) ∧ X.card - B₀ h < U.card := by
  obtain ⟨U,u,l⟩ := outsideBound p i rfl m z sz pos ok ns
  have us := (memBlocks.mp u).1.1.trans sdiff_subset
  rw [card_sdiff_of_subset us] at l
  refine ⟨U,⟨u,by omega⟩,?_⟩
  rintro T ⟨t,b⟩
  by_contra ne
  have dis : Disjoint T U := disjoint_left.mpr fun _ a d =>
    ne (blockEqual (memBlocks.mp t) (memBlocks.mp u) a d)
  have k := card_le_card (union_subset ((memBlocks.mp t).1.1.trans sdiff_subset) us)
  rw [card_union_of_disjoint dis] at k
  omega

end C3
