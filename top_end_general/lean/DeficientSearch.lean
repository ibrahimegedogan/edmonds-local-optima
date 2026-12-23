module
public import DeficientAssignments

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

theorem deficientHigh (v : verts G ⊆ X) (w : good G M)
    (i : x ∈ Bset G X) (j : U ∈ blocks G (Dset G X)) (c : Contact M x U) :
    ∃ R : Finset V, ∃ C : Edges V, R.card + C.card ≤ (blocks G (Dset G X)).card + 1 ∧
      ∀ y ∈ Bset G X, ∀ T ∈ blocks G (Dset G X), Contact M y T → y ∈ R ∧ T ∈ C := by
  let D := blocks G (Dset G X)
  let B := Bset G X
  have sub (a U) (k : Contact M a U) : Contact G a U := by
    obtain ⟨y,l,h⟩ := k; exact ⟨_,l,h.1,w.1.sub h.2⟩
  obtain ⟨g,⟨inj,h⟩,eq⟩ := rowForce i j (sub _ _ c)
  let f (a : B) : D := ⟨g a.val,(h _ a.2).1⟩
  have fi : Function.Injective f := fun a b l => Subtype.ext (inj a.2 b.2 (congrArg Subtype.val l))
  let E (u t : D) := ∀ a : B, f a = u → Contact G a.val t.val
  let W (u t : D) := ∃ a : B, f a = u ∧ Contact M a.val t.val
  have diag (u) : E u u := by intro a l; subst u; exact (h _ a.2).2
  have sur : surplus E := by
    intro T ne pr
    by_cases z : ∃ u ∈ T, ∀ a, f a ≠ u
    · obtain ⟨u,l,t⟩ := z
      have full : columns E T = univ := eq_univ_of_forall fun _ =>
        colMem.mpr ⟨_,l,fun a b => (t a b).elim⟩
      rw [full]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,pr⟩)
    push Not at z
    let R := B.filter fun a => ∃ u ∈ T, g a = u.val
    have t : T.image Subtype.val ⊆ R.image g := by
      intro S k
      obtain ⟨u,l,rfl⟩ := mem_image.mp k
      obtain ⟨a,eq⟩ := z u l
      have r : g a.val = u.val := congrArg Subtype.val eq
      exact mem_image.mpr ⟨a.val,mem_filter.mpr ⟨a.2,_,l,r⟩,r⟩
    have le := (card_le_card t).trans card_image_le
    rw [card_image_of_injective _ Subtype.val_injective] at le
    have lt := strictSurplus (show R ⊆ Bset G X from filter_subset _ _)
      (card_pos.mp ((card_pos.mpr ne).trans_le le))
    apply (le.trans_lt lt).trans_le
    refine (card_le_card ?_).trans (card_image_le (s := columns E T) (f := Subtype.val))
    intro S k
    obtain ⟨l,a,r,p⟩ := mem_filter.mp k
    obtain ⟨av,u,b,d⟩ := mem_filter.mp r
    refine mem_image.mpr ⟨⟨S,l⟩,colMem.mpr ⟨u,b,?_⟩,rfl⟩
    intro y a'
    have e := fi (a'.trans (show f ⟨a,av⟩ = u from Subtype.ext d).symm)
    rw [e]; exact p
  have ws (u t) (a : W u t) : E u t := by
    obtain ⟨b,l,k⟩ := a
    intro y e; rw [fi (e.trans l.symm)]; exact sub _ _ k
  have rare : marksRare E W := by
    intro p pinj hp u t b d
    let z (a : B) := (p (f a)).val
    have zi : Function.Injective z := Subtype.val_injective.comp (pinj.comp fi)
    obtain ⟨N,n,l⟩ := realizeRows v w.1 z zi (fun a => ⟨(p (f a)).2,hp _ a rfl⟩)
    obtain ⟨a,rfl,ha⟩ := b
    obtain ⟨b,rfl,hb⟩ := d
    obtain ⟨y,k,h1,h2⟩ := l a ha
    obtain ⟨u,_,g1,g2⟩ := l b hb
    have e := (pairScore _ _).mp w.2.2 N n _ h1.2 _ g1.2 h2.2 g2.2
    have a' : b.val ∈ ({a.val,y} : Finset V) := by rw [e]; simp
    have yv := (memBlocks.mp (p (f a)).2).1.1 k
    exact congrArg f (Subtype.ext ((mem_insert.mp a').resolve_right
      (fun h => (mem_sdiff.mp b.2).2 ((mem_singleton.mp h).symm ▸ yv))).symm)
  have root : W ⟨U,j⟩ ⟨U,j⟩ := ⟨⟨x,i⟩,Subtype.ext eq,c⟩
  obtain ⟨R,C,hc,mark,_⟩ := assignmentCount diag sur ws rare root
  let A := B.filter fun a => g a ∈ R.image Subtype.val
  have ac : A.card ≤ R.card := by
    have sub : A ⊆ B := filter_subset _ _
    rw [← card_image_iff.mpr (show Set.InjOn g A from fun _ a _ b => inj (sub a) (sub b))]
    exact (card_le_card (show A.image g ⊆ R.image Subtype.val from
      image_subset_iff.mpr fun _ l => (mem_filter.mp l).2)).trans card_image_le
  refine ⟨A,C.image Subtype.val,?_,?_⟩
  · rw [Fintype.card_coe] at hc
    exact (Nat.add_le_add ac card_image_le).trans hc.le
  intro a l T k h
  have b := mark _ ⟨T,k⟩ (show W (f ⟨a,l⟩) ⟨T,k⟩ from ⟨_,rfl,h⟩)
  exact ⟨mem_filter.mpr ⟨l,mem_image_of_mem _ b.1⟩,mem_image_of_mem _ b.2⟩

theorem globalSeparator (v : verts G ⊆ X) (w : good G M) :
    (Bset G X).card ≤ X.card - 2*nu G + 5 := by
  let D := Dset G X
  let C := blocks G D
  have cnt := gallaiCount G X
  rw [allInside v] at cnt
  change C.card = _ at cnt
  have bound := card_le_card (inter_subset_left : (X \ verts M) ∩ D ⊆ X \ verts M)
  rw [card_sdiff_of_subset ((vmono w.1.sub).trans v),w.1.count] at bound
  have h := w.2.1
  have holes := card_le_card ((vmono w.1.sub).trans v)
  rw [w.1.count] at holes
  have min := sum_le_sum (s := C) (f := fun _ => 1) (g := portsIn M (X \ verts M))
    (fun U i => by have := dOdd v w.1 i; omega)
  rw [show (∑ U ∈ C, portsIn M (X \ verts M) U) = _ from dPorts v w.1] at min
  simp at min
  change C.card ≤ ((X \ verts M) ∩ D).card + (boundary M D).card at min
  have lower : (Bset G X).card ≤ (boundary M D).card + 2 := by omega
  by_cases ne : (boundary M D).Nonempty
  · obtain ⟨e,i⟩ := ne
    obtain ⟨x,j,y,b,h',_⟩ := dCross v w.1 i
    obtain ⟨U,l,p⟩ := blockExists G b
    obtain ⟨R,A,ub,mark⟩ := deficientHigh v w j l ⟨_,p,h'⟩
    have ac : markedCols C M ⊆ A := by
      intro T r
      obtain ⟨c,f,t⟩ := mem_filter.mp r
      have q := (mem_filter.mp (blocksAtB G X c)).1
      obtain ⟨a,z,b,bv,d,rfl⟩ := columnExit w.1 ((vmono w.1.sub).trans v) q t
      exact (mark _ z _ c ⟨_,bv,d.1,(mem_filter.mp t).1⟩).2
    have rc : (boundary M D).card ≤ R.card := by
      have one (e) (k : e ∈ boundary M D) : ∃ a ∈ R, a ∈ e := by
        obtain ⟨a,z,b,bv,d,rfl⟩ := dCross v w.1 k
        obtain ⟨T,c,t⟩ := blockExists G bv
        exact ⟨a,(mark _ z _ c ⟨_,t,d⟩).1,by simp⟩
      choose f g a using one
      let u (t : boundary M D) : R := ⟨_,g _ t.2⟩
      have inj : Function.Injective u := by
        intro i j z
        have eq : f _ i.2 = f _ j.2 := congrArg Subtype.val z
        exact Subtype.ext (w.1.uniq (mem_filter.mp i.2).1 (mem_filter.mp j.2).1
          (a _ i.2) (eq.symm ▸ a _ j.2))
      simpa using Fintype.card_le_of_injective u inj
    have sub : D ⊆ X := filter_subset _ _
    have miss := missingColumns (matchHoles v w.1)
      (show C = blocks G (X \ (X \ D)) by rw [show X \ (X \ D) = D by ext; simp; grind])
      (fun _ q => gallaiFC (memBlocks.mp q))
    rw [card_sdiff_of_subset ((vmono w.1.sub).trans v),w.1.count] at miss
    have := card_le_card ac
    change R.card + A.card ≤ C.card + 1 at ub
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at lower
  omega

theorem deficientBounded (v : verts G ⊆ X) (w : good G M) (cut : X.card - 2*nu G ≤ 64) :
    (Dset G X ∪ Bset G X).card ≤ 4632 := by
  have cnt := gallaiCount G X
  rw [allInside v,add_comm] at cnt
  have h := deficientRegionSize (cut.trans (by decide)) (globalSeparator v w) rfl
    (fun Q i => (globalColumnNine v w i).trans (by decide)) cnt
  rw [blockUnion,add_comm] at h
  exact (card_union_le _ _).trans h

end General
