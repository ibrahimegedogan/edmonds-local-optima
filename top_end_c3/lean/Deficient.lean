module
public import RowPrices

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}


variable {h d : ℕ}

theorem filteredWitness {I : Type} {P : I → Prop} {dp : DecidablePred P}
    {s : Finset I} {i : I} (a : i ∈ @Finset.filter I P dp s) : P i := by
  let _ := dp
  exact (mem_filter.mp a).2

theorem deficientRows (v : verts G ⊆ X) (w : Witness G M h) :
    (Bset G X).card ≤ 3*h + 2 := by
  let C := blocks G (Dset G X)
  have cnt := gallaiCount G X
  rw [allInside v] at cnt
  have miss := missingColumns (matchHoles v w.1)
    (show C = blocks G (X \ (X \ Dset G X)) by
      have sub : Dset G X ⊆ X := filter_subset _ _
      rw [show X \ (X \ Dset G X) = Dset G X by ext; simp; grind])
    (fun _ q => gallaiFC (memBlocks.mp q))
  have mv := (vmono w.1.sub).trans v
  rw [card_sdiff_of_subset mv,w.1.count] at miss
  have sz := w.2.1
  change C.card = _ at cnt
  have gap : (Bset G X).card ≤ (markedCols C M).card + 2 := by omega
  by_cases ne : (markedCols C M).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at gap
    omega
  obtain ⟨U,u⟩ := ne
  have cc : C ⊆ blocks G (X \ Bset G X) :=
    fun _ l => (mem_filter.mp (blocksAtB G X l)).1
  have j := (mem_filter.mp u).1
  obtain ⟨⟨x,i⟩,c⟩ := markRow w.1 mv cc u
  change Contact M x U at c
  let D := blocks G (Dset G X)
  let B := Bset G X
  have sub (a U) (k : Contact M a U) : Contact G a U := by
    obtain ⟨y,l,h⟩ := k; exact ⟨_,l,h.1,w.1.sub h.2⟩
  obtain ⟨g,⟨inj,gh⟩,_⟩ := rowForce i j (sub _ _ c)
  let f (a : B) : D := ⟨g a.val,(gh _ a.2).1⟩
  have fi : Function.Injective f := fun a b l => Subtype.ext (inj a.2 b.2 (congrArg Subtype.val l))
  let E (u t : D) := ∀ a : B, f a = u → Contact G a.val t.val
  let W (u t : D) := ∃ a : B, f a = u ∧ Contact M a.val t.val
  have diag (u) : E u u := by intro a l; subst u; exact (gh _ a.2).2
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
  have cheap : Cheap E W h := by
    intro p pinj hp
    let z (a : B) := (p (f a)).val
    have zi : Function.Injective z := Subtype.val_injective.comp (pinj.comp fi)
    obtain ⟨N,n,l⟩ := realizeRows v w.1 z zi (fun a => ⟨(p (f a)).2,hp _ a rfl⟩)
    let P := univ.filter fun a : B => Contact M a.val (z a)
    apply le_trans (b := (P.image f).card)
    · apply card_le_card
      intro i r
      obtain ⟨a,rfl,r⟩ := filteredWitness r
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,r⟩,rfl⟩
    rw [card_image_of_injective _ fi]
    apply le_trans _ ((bestGe n.toMatch n.size M).trans w.2.2)
    exact countedContacts P z Subtype.val Subtype.val_injective.injOn
      (fun a _ _ i => (mem_sdiff.mp ((memBlocks.mp (cc (p (f a)).2)).1.1 i)).2)
      (fun a _ => a.2) (fun a k => l a (mem_filter.mp k).2)
  have full : univ.image (fun i : D => i.val) = C := by ext; simp [C,D]
  have t := project w.1 mv cc f fi _ full diag sur cheap
    (fun _ a _ b l => (a b l).elim) (fun a _ c => ⟨a,rfl,c⟩) ws gap
  omega

theorem deficientRowsWeak (v : verts G ⊆ X) (w : Witness G M h) (d : ℕ) :
    (Bset G X).card ≤ 2+(d+3)*h := by
  have t := deficientRows v w
  rw [Nat.add_mul]; omega

def regionLimit (d h : ℕ) := 3*h+2+(3*h+2+d)*(3*(2*h+1))

theorem regionBound (s : Simple G) (v : verts G ⊆ X) (w : Witness G M h)
    (cap : X.card - 2*nu G ≤ d) :
    (Dset G X ∪ Bset G X).card ≤ regionLimit d h := by
  have ct := gallaiCount G X
  rw [allInside v] at ct
  have b := deficientRows v w
  have le : (blocks G (Dset G X)).card ≤ 3*h+2+d := by omega
  have a : (Dset G X).card ≤ (3*h+2+d)*(3*(2*h+1)) := by
    calc
      _ = (verts (blocks G (Dset G X))).card := by rw [blockUnion]
      _ ≤ ∑ U ∈ blocks G (Dset G X), U.card := card_biUnion_le
      _ ≤ ∑ _ ∈ blocks G (Dset G X), 3*(2*h+1) := sum_le_sum fun _ i => globalColumn s v w i
      _ ≤ _ := by rw [sum_const]; exact Nat.mul_le_mul_right _ le
  exact (card_union_le _ _).trans (by unfold regionLimit; omega)

end C3
