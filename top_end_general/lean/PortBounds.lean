module
public import RowProjection

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {R Z : Finset V} {C : Edges V}

def markedCols (C M : Edges V) := C.filter fun U => (boundary M U).Nonempty

theorem projectedHigh (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (c : C = blocks G (X \ R)) (m : Match G M) (ok : ScoreOne G X M)
    (v : a ∈ R) (j : U ∈ C) (aU : Contact M a U) :
    ∃ A : Finset V, ∃ B : Edges V, A.card + B.card = R.card + 1 ∧
      ∀ y ∈ R, ∀ T ∈ C, Contact M y T → y ∈ A ∧ T ∈ B := by
  have rX := (rowBarrier p.1 i).1
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p i
  rw [← r,← c] at cnt fc
  rw [← r] at rX
  have sub (y T) (h : Contact M y T) : Contact G y T := by
    obtain ⟨z,b,d⟩ := h; exact ⟨_,b,d.1,m.sub d.2⟩
  obtain ⟨f,inj,d,e⟩ := diagonalAt p i r c v j (sub _ _ aU)
  let E (u t : R) := Contact G u.val (f t)
  let W (u t : R) := Contact M u.val (f t)
  have all := fullImage inj (fun u => (d u).1) (cnt.trans (Fintype.card_coe R).symm)
  have sur : surplus E := by
    intro D ne pr
    have s : D.image Subtype.val ⊂ R := by
      refine ⟨image_subset_iff.mpr (fun b _ => b.2),fun h => pr (eq_univ_of_forall fun b => ?_)⟩
      obtain ⟨a,l,q⟩ := mem_image.mp (h b.2)
      exact (Subtype.ext q : a = b) ▸ l
    have lt := strictRows p i r s (ne.image _)
    rw [card_image_of_injective _ Subtype.val_injective,← c] at lt
    apply lt.trans_le
    refine (card_le_card ?_).trans (card_image_le (s := columns E D) (f := f))
    intro T u
    obtain ⟨k,y,l,h⟩ := mem_filter.mp u
    rw [← all] at k
    obtain ⟨z,_,rfl⟩ := mem_image.mp k
    obtain ⟨b,bD,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨z,colMem.mpr ⟨b,bD,h⟩,rfl⟩
  have rare : marksRare E W := by
    intro t ht he b z hb hz
    obtain ⟨F,q,l⟩ := realizeContacts rX c cnt fc (f ∘ t) (inj.comp ht)
      (fun u => ⟨(d _).1,he u⟩) M m
    obtain ⟨_,y,yv,ay,fy⟩ := l b hb
    obtain ⟨_,w,_,aw,fw⟩ := l z hz
    have eq := ok _ ay.2 _ aw.2 ⟨_,q,fy.2,fw.2⟩
    have h : z.val ∈ ({b.val,y} : Finset V) := by rw [eq]; simp
    have out := (mem_sdiff.mp ((memBlocks.mp (show (f ∘ t) b ∈ blocks G (X \ R)
      by rw [← c]; exact (d _).1)).1.1 yv)).2
    exact Subtype.ext ((mem_insert.mp h).resolve_right
      (fun u => out (mem_singleton.mp u ▸ z.2))).symm
  have root : W ⟨a,v⟩ ⟨a,v⟩ := by unfold W; rw [e]; exact aU
  obtain ⟨A,B,k,h,_⟩ := assignmentCount (fun u => (d u).2) sur (fun _ _ => sub _ _) rare root
  refine ⟨A.image Subtype.val,B.image f,?_,?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ inj,k,
      Fintype.card_coe]
  intro y yv T tv mark
  rw [← all] at tv
  obtain ⟨z,_,rfl⟩ := mem_image.mp tv
  have l := h ⟨y,yv⟩ z mark
  exact ⟨mem_image_of_mem _ l.1,mem_image_of_mem _ l.2⟩

theorem contactBound (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (c : C = blocks G (X \ R)) (m : Match G M) (mv : verts M ⊆ X) (ok : ScoreOne G X M) :
    (boundary M R).card + (markedCols C M).card ≤ R.card + 1 := by
  obtain ⟨_,k,_⟩ := elementaryColumns p i
  rw [← r,← c] at k
  have one (e) (j : e ∈ boundary M R) :
      ∃ a ∈ R, ∃ U ∈ C, Contact M a U ∧ a ∈ e := by
    obtain ⟨a,v,y,n,h,rfl⟩ := crossPairIn m.two j
    obtain ⟨U,l,t⟩ := blockExists G (mem_sdiff.mpr ⟨mv (memV.mpr ⟨_,h.2,by simp⟩),n⟩)
    exact ⟨_,v,_,by rw [c]; exact l,⟨_,t,h⟩,by simp⟩
  by_cases b : (boundary M R).Nonempty
  · obtain ⟨e,j⟩ := b
    obtain ⟨a,v,U,l,h,_⟩ := one e j
    obtain ⟨A,B,eq,t⟩ := projectedHigh p i r c m ok v l h
    have sub : markedCols C M ⊆ B := by
      intro T d
      obtain ⟨k,f,w⟩ := mem_filter.mp d
      obtain ⟨u,o,y,q,ag,rfl⟩ := columnExit m mv (show T ∈ blocks G (X \ R) by rw [← c]; exact k) w
      exact (t u o T k ⟨y,q,ag.1,(mem_filter.mp w).1⟩).2
    rw [← eq]
    refine Nat.add_le_add ?_ (card_le_card sub)
    choose f fr g gc mark fe using one
    rw [← Fintype.card_coe (boundary M R)]
    let u (z : boundary M R) : A := ⟨f _ z.2,(t _ (fr _ z.2) _ (gc _ z.2) (mark _ z.2)).1⟩
    rw [← Fintype.card_coe A]
    apply Fintype.card_le_of_injective u
    intro y z l
    have eq' : f _ y.2 = f _ z.2 := congrArg Subtype.val l
    exact Subtype.ext (m.uniq (mem_filter.mp y.2).1 (mem_filter.mp z.2).1
      (fe _ y.2) (eq'.symm ▸ fe _ z.2))
  have le : (markedCols C M).card ≤ C.card := card_le_card (filter_subset _ _)
  rw [not_nonempty_iff_eq_empty.mp b,card_empty]
  omega

theorem missingColumns (m : PM G (X \ Z) M) (c : C = blocks G (X \ R))
    (fc : ∀ U ∈ C, FC G U) :
    C.card ≤ (markedCols C M).card + Z.card := by
  let D := C \ markedCols C M
  have a (U) (u : U ∈ D) : 1 ≤ (Z ∩ U).card := by
    obtain ⟨j,n⟩ := mem_sdiff.mp u
    have z := not_nonempty_iff_eq_empty.mp (show ¬ (boundary M U).Nonempty from
      fun h => n (mem_filter.mpr ⟨j,h⟩))
    have o := oddPort m (show U ∈ blocks G (X \ R) by rw [← c]; exact j) (fc _ j)
    rw [portsIn,z,card_empty] at o
    omega
  have h := (sum_le_sum a).trans (sum_le_sum_of_subset (show D ⊆ C from sdiff_subset))
  rw [c,columnPartition] at h
  have u := card_le_card (inter_subset_left : Z ∩ (X \ R) ⊆ Z)
  have j : markedCols C M ⊆ C := filter_subset _ _
  have e : D.card = C.card - (markedCols C M).card := card_sdiff_of_subset j
  simp at h
  omega



theorem separatorRows {N : Edges V} {b d : ℕ} (p : Elementary G X) (i : x ∈ X)
    (r : R = rows G X x) (cnt : R.card = b + d)
    (m : PM G (X \ Z) M) (z : Z ⊆ X) (sz : Z.card = 2)
    (sub : N ⊆ M) (ok : ScoreOne G X N) (loss : (boundary M R \ N).card ≤ d) :
    b ≤ d + 5 := by
  let C := blocks G (X \ R)
  have mv := m.2.subset.trans sdiff_subset
  have bound := contactBound p i r (show C = _ from rfl) (m.1.part sub) ((vmono sub).trans mv) ok
  have h := (elementaryPorts p i m z sz).1
  obtain ⟨_,k,fc⟩ := elementaryColumns p i
  have rr := (rowBarrier p.1 i).1
  rw [← r] at h k fc rr
  have q := missingColumns m (show C = _ from rfl) fc
  have id := portIdentity m rr
  unfold portsIn at id
  have le : (boundary M R).card ≤ (boundary N R).card + d := by
    have e : boundary M R ∩ N = boundary N R := by ext; simp [boundary]; grind
    have a := card_sdiff_add_card_inter (boundary M R) N
    rw [e] at a
    omega
  have loss' : (markedCols C M).card ≤ (markedCols C N).card + d := by
    let D := markedCols C M \ markedCols C N
    have f (U) (j : U ∈ D) : ∃ e ∈ boundary M R \ N, e ∈ boundary M U := by
      obtain ⟨a,l⟩ := mem_sdiff.mp j
      obtain ⟨c,e,t⟩ := mem_filter.mp a
      obtain ⟨x,r',y,yv,ag,rfl⟩ := columnExit m.1 mv c t
      have yn := (mem_sdiff.mp ((memBlocks.mp c).1.1 yv)).2
      exact ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp t).1,
        (pairCross ag.1).mpr (.inl ⟨r',yn⟩)⟩,fun u =>
        l (mem_filter.mpr ⟨c,_,mem_filter.mpr ⟨u,(mem_filter.mp t).2⟩⟩)⟩,t⟩
    choose e g a using f
    let u (i : D) : ↥(boundary M R \ N) := ⟨_,g _ i.2⟩
    have inj : Function.Injective u := by
      intro U T eq
      have t := a _ T.2
      rw [← show e U U.2 = e T T.2 from congrArg Subtype.val eq] at t
      have cu := (mem_filter.mp (mem_sdiff.mp U.2).1).1
      have ct := (mem_filter.mp (mem_sdiff.mp T.2).1).1
      obtain ⟨x,l,y,w,ag,h'⟩ := columnExit m.1 mv cu (a _ U.2)
      rw [h'] at t
      have n : x ∉ T.val := fun b => (mem_sdiff.mp ((memBlocks.mp ct).1.1 b)).2 l
      exact Subtype.ext (blockEqual (memBlocks.mp cu) (memBlocks.mp ct) w
        (((pairCross ag.1).mp (mem_filter.mp t).2).resolve_left fun u => n u.1).1)
    have b' := Fintype.card_le_of_injective u inj
    simp only [Fintype.card_coe] at b'
    have t := card_sdiff_add_card_inter (markedCols C M) (markedCols C N)
    have aa := card_le_card (inter_subset_right : markedCols C M ∩ markedCols C N ⊆ markedCols C N)
    unfold D at b'
    omega
  change C.card = R.card at k
  omega

theorem fivePorts (p : Elementary G X) (i : x ∈ X) (m : PM G (X \ Z) M)
    (z : Z ⊆ X) (sz : Z.card = 2) (ok : ScoreOne G X M) : (rows G X x).card ≤ 5 :=
  separatorRows (d := 0) p i rfl rfl m z sz (Subset.refl M) ok
    (by rw [boundary,sdiff_eq_empty_iff_subset.mpr (filter_subset _ _),card_empty])

theorem fullRows (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (m : PM G (X \ Z) M) (z : Z ⊆ X) (sz : Z.card = 2) (ok : ScoreOne G X M)
    (zero : (Z ∩ R).card + (inside M R).card = 0) :
    R.card ≤ 3 ∧ ∃ U ∈ blocks G (X \ R),
      (boundary M U).card = R.card ∧ ∀ T ∈ blocks G (X \ R), T ≠ U → boundary M T = ∅ := by
  let C := blocks G (X \ R)
  have b := contactBound p i r (show C = _ from rfl) m.1 (m.2.subset.trans sdiff_subset) ok
  have h := portIdentity m (show R ⊆ X by rw [r]; exact (rowBarrier p.1 i).1)
  unfold portsIn at h
  have k : (markedCols C M).card ≤ 1 := by omega
  have pos : 0 < R.card := card_pos.mpr ⟨x,by rw [r]; exact mem_insert_self _ _⟩
  have eq := columnSum m.1 (m.2.subset.trans sdiff_subset) R
  change ∑ U ∈ C, (boundary M U).card = _ at eq
  have ex : (markedCols C M).Nonempty := by
    by_contra n
    rw [sum_eq_zero fun U j => card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      fun t => n ⟨U,mem_filter.mpr ⟨j,t⟩⟩)] at eq
    omega
  obtain ⟨U,u⟩ := ex
  have l (T) (j : T ∈ C) (d : T ≠ U) : boundary M T = ∅ :=
    not_nonempty_iff_eq_empty.mp fun t => d (card_le_one.mp k T (mem_filter.mpr ⟨j,t⟩) U u)
  have j := (mem_filter.mp u).1
  rw [sum_eq_single_of_mem U j (fun T t d => by rw [l T t d,card_empty])] at eq
  have ub := (elementaryPorts p i m z sz).2.1
  rw [← r] at ub
  have t := ub U j
  unfold portsIn at t
  exact ⟨by omega,U,j,by omega,l⟩

end General
