module
public import CellCompleteness

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

def fixedLimit (k h : ℕ) := regionLimit k h + h*h + h*(2+(5*h+1)*(3*h+2))

def rooted (G : Edges V) (X J Y : Finset V) :=
  ∃ x ∈ J, ∃ D, rootBlock G X J x D ∧ Y = D.erase x

theorem rootedExterior (g : Simple G) (v : verts G ⊆ X) (j : J ∈ ordinary G X)
    (r : rooted G X J Y) : Exterior G X J Y := by
  obtain ⟨x,i,D,d,rfl⟩ := r
  obtain ⟨T,t,u⟩ := chooseExterior g v j i
  have eq := blockEqual (memBlocks.mp d.1) (memBlocks.mp t.1) d.2 t.2
  exact eq.symm ▸ u

def footprints (G C : Edges V) (Yj Zj : Finset V → Finset V) (J : Finset V) :=
  foot J (blocks G (Yj J) \ specialPockets G J (Yj J) (Zj J) C ∅)

def BoundedSearch (G : Edges V) (X : Finset V) (k h : ℕ) :=
  ∃ (C B : Edges V) (R : Finset V) (Yj Zj : Finset V → Finset V) (s : Finset V → ℕ),
    let D := cell C (footprints G C Yj Zj) R
    C ⊆ ordinary G X ∧ C.card ≤ h ∧ Match G B ∧ B.card ≤ fixedLimit k h ∧
    R ⊆ X ∧ (X \ R).card ≤ k+2+2*fixedLimit k h ∧ Disjoint (verts B) R ∧
    (verts B ∪ R).card + 2 = 2 * nu G ∧
    best G (nu G) B + ∑ J ∈ C, s J ≤ h ∧
    (∀ J ∈ C, rooted G X J (Yj J) ∧ Zj J ⊆ J ∪ Yj J ∧ (Zj J).card = 2 ∧
      1 ≤ s J ∧ CellTest G J (Yj J) (D J) (s J)) ∧
    HasPM (forb G) (R \ C.biUnion D)

theorem searchSound (g : Simple G) (v : verts G ⊆ X) (t : BoundedSearch G X k h) :
    ∃ M, Witness G M h := by
  obtain ⟨C,B,R,Yj,Zj,s,c,_,b,_,_,_,sep,cnt,cost,checks,F,f⟩ := t
  let D := cell C (footprints G C Yj Zj) R
  have localPM (J) (j : J ∈ C) : ∃ M, PM G (D J) M ∧ best G (nu G) M ≤ s J := by
    obtain ⟨r,_,_,_,p⟩ := checks J j
    exact cellSound v (c j) (rootedExterior g v (c j) r) p
  choose! L a z using localPM
  have l := mergeOn C D L a (fun _ j _ _ n => cellApart j n)
  have u : C.biUnion D ⊆ R := by
    intro x i
    obtain ⟨_,_,p⟩ := mem_biUnion.mp i
    exact (mem_filter.mp p).1
  have lf := joinPM l (show PM G (R \ C.biUnion D) F from
    ⟨f.1.mono (filter_subset _ _),f.2⟩) disjoint_sdiff
  rw [Finset.union_sdiff_of_subset u] at lf
  have m := joinPM (show PM G (verts B) B from ⟨b,rfl⟩) lf sep
  refine ⟨_,m.1,?_,bestLe ?_⟩
  · rw [← m.2,m.1.count] at cnt
    omega
  intro N n r
  have dis : Disjoint N F := disjoint_left.mpr fun _ i j =>
    (mem_filter.mp (f.1.sub j)).2 ⟨N,⟨n,r⟩,i⟩
  rw [inter_union_distrib_left,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp dis,
    union_empty,inter_biUnion]
  exact (card_union_le _ _).trans ((Nat.add_le_add (bestGe n r B)
    (card_biUnion_le.trans (sum_le_sum fun J j => (bestGe n r (L J)).trans (z J j)))).trans cost)

theorem searchComplete (g : Simple G) (v : verts G ⊆ X) (cap : X.card-2*nu G ≤ k)
    (w : Witness G M h) : BoundedSearch G X k h := by
  let C := active G M X h
  have c : C ⊆ ordinary G X := filter_subset _ _
  have small : C.card ≤ h := activeCount v w.2.2 _
  have roots (J) (j : J ∈ C) : ∃ Y, rooted G X J Y ∧ Exterior G X J Y := by
    obtain ⟨x,a⟩ := (memBlocks.mp (c j)).2.1
    obtain ⟨D,r,u⟩ := chooseExterior g v (c j) a
    exact ⟨_,⟨_,a,_,r,rfl⟩,u⟩
  choose! Yj r u using roots
  let Zj (J) := loss M (J ∪ Yj J)
  let B := locked G M C Yj
  let L := rest G M C Yj
  let R := verts L
  let D := zone G M C Yj
  have sub : B ⊆ M := lockSub _ _ _ _
  have b := w.1.part sub
  have l : Match G L := w.1.part sdiff_subset
  have rs : R ⊆ X := (vmono l.sub).trans v
  have dis : Disjoint (verts B) R := w.1.separate sub sdiff_subset disjoint_sdiff
  have cn : (verts B ∪ R).card + 2 = 2*nu G := by
    have q : R = verts M \ verts B := complementVerts w.1 sub
    rw [q,Finset.union_sdiff_of_subset (vmono sub),w.1.count,w.2.1.symm]
    omega
  have lim : B.card ≤ fixedLimit k h := by
    refine (card_union_le _ _).trans (Nat.add_le_add (paidCount g v w cap)
      (card_biUnion_le.trans ((sum_le_sum fun J j => footSize v w j (u J j)).trans ?_)))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ small
  have size : (X \ R).card ≤ k+2+2*fixedLimit k h := by
    rw [card_union_of_disjoint dis,b.count] at cn
    rw [card_sdiff_of_subset rs]
    omega
  refine ⟨C,B,R,Yj,Zj,componentCap G M,c,small,b,lim,rs,size,dis,cn,
    totalCaps g v c w sub (fun _ j _ i => lockAvoid w.1 c j i),?_,?_⟩
  · intro J j
    exact ⟨r J j,sdiff_subset,(fullActive v w j (u _ j)).1,capPositive j,
      cellComplete g v w j (u _ j)⟩
  have t : ∀ J ∈ C, Tracks L (D J) := fun _ i => zoneTracks w.1 i
  have a := tracksPM l (tailTracks t) sdiff_subset
  refine ⟨_,⟨?_,a.1.two,a.1.uniq⟩,a.2⟩
  intro e i
  refine mem_filter.mpr ⟨a.1.sub i,?_⟩
  intro p
  have z := (mem_filter.mp i).1
  obtain ⟨J,j,q⟩ := remainingPaid w.1 z p
  obtain ⟨x,h⟩ := card_pos.mp (by rw [l.two _ z]; decide : 0 < e.card)
  exact (mem_sdiff.mp ((mem_filter.mp i).2 h)).2
    (mem_biUnion.mpr ⟨_,j,coreZone c j (memV.mpr ⟨_,z,h⟩) (q h)⟩)

end C3
