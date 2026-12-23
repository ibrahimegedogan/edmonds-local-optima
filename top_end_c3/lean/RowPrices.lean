module
public import Prices
public import Cone

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {R : Finset V} {C : Edges V}

theorem markRow (m : Match G M) (v : verts M ⊆ X)
    (c : C ⊆ blocks G (X \ R)) (i : U ∈ markedCols C M) :
    ∃ a : R, Contact M a.val U := by
  obtain ⟨j,e,l⟩ := mem_filter.mp i
  obtain ⟨x,k,y,b,d,rfl⟩ := columnExit m v (c j) l
  exact ⟨⟨x,k⟩,y,b,d.1,(mem_filter.mp l).1⟩

theorem countedContacts {I : Type} (P : Finset I) (col : I → Finset V)
    (row : I → V) (inj : Set.InjOn row P)
    (sep : ∀ i ∈ P, ∀ y ∈ col i, y ∉ R) (real : ∀ i ∈ P, row i ∈ R)
    (joint : ∀ i ∈ P, ∃ y ∈ col i, adj M (row i) y ∧ adj F (row i) y) :
    P.card ≤ (F ∩ M).card := by
  choose y v a b using joint
  apply card_le_card_of_injOn (fun i => if j : i ∈ P then ({row i,y i j} : Finset V) else ∅)
  · intro i j
    change i ∈ P at j
    simp only [j,dite_true]
    exact mem_inter.mpr ⟨(b i j).2,(a i j).2⟩
  intro i j t l eq
  change i ∈ P at j
  change t ∈ P at l
  simp only [j,l,dite_true] at eq
  have m : row i ∈ ({row t,y t l} : Finset V) := by rw [← eq]; simp
  exact inj j l ((mem_insert.mp m).resolve_right fun r =>
    sep t l _ (v t l) (mem_singleton.mp r ▸ real i j))

theorem project {I : Type} [Fintype I] {E W : I → I → Prop}
    (m : Match G M) (v : verts M ⊆ X) (c : C ⊆ blocks G (X \ R))
    (ρ : R → I) (ir : Function.Injective ρ) (f : I → Finset V) (all : univ.image f = C)
    (diag : ∀ i, E i i) (sur : surplus E) (cheap : Cheap E W h)
    (dum : ∀ i, (∀ a, ρ a ≠ i) → ∀ j, E i j)
    (liftM : ∀ a : R, ∀ j, Contact M a.val (f j) → W (ρ a) j)
    (sub : ∀ i j, W i j → E i j)
    (gap : R.card ≤ (markedCols C M).card + k) : (markedCols C M).card ≤ (k+1)*h := by
  let J := markedCols C M
  have pick (u : J) : ∃ a : R, Contact M a.val u.val := markRow m v c u.2
  choose a mark using pick
  have find (u : J) : ∃ i, f i = u.val := by
    have g := (mem_filter.mp u.2).1
    rw [← all] at g
    obtain ⟨i,_,eq⟩ := mem_image.mp g
    exact ⟨i,eq⟩
  choose b col using find
  have ib : Function.Injective b := fun i j e => Subtype.ext
    ((col i).symm.trans ((congrArg f e).trans (col j)))
  have ia : Function.Injective a := by
    intro i j d
    obtain ⟨y,l,u⟩ := mark i
    obtain ⟨z,r,t⟩ := mark j
    rw [← d] at t
    have eq := m.uniq u.2 t.2 (mem_insert_self _ _) (mem_insert_self _ _)
    have zy : y ∈ ({(a i).val,z} : Finset V) := by rw [← eq]; simp
    have e := mem_singleton.mp ((mem_insert.mp zy).resolve_left u.1.symm)
    exact Subtype.ext (blockEqual (memBlocks.mp (c (mem_filter.mp i.2).1))
      (memBlocks.mp (c (mem_filter.mp j.2).1)) l (e.symm ▸ r))
  have t := coverage (h := h) (k := k) diag sur cheap (univ.image ρ)
    (fun i out => dum i (fun z e => out (mem_image.mpr ⟨_,mem_univ z,e⟩)))
    (ρ ∘ a) b (fun u => mem_image_of_mem _ (mem_univ _)) (ir.comp ia) ib
    (fun u => liftM _ _ (by rw [col]; exact mark u)) sub
    (by rw [card_image_of_injective _ ir,card_univ,Fintype.card_coe,Fintype.card_coe]; exact gap)
  simpa only [Fintype.card_coe,J] using t

theorem missingOffRows (m : PM G (X \ Z) M) (c : C = blocks G (X \ R))
    (fc : ∀ U ∈ C, FC G U) :
    C.card ≤ (markedCols C M).card + (Z \ (R)).card := by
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
  have u := card_le_card (show Z ∩ (X \ R) ⊆ Z \ R from fun _ i =>
    mem_sdiff.mpr ⟨(mem_inter.mp i).1,(mem_sdiff.mp (mem_inter.mp i).2).2⟩)
  have j : markedCols C M ⊆ C := filter_subset _ _
  have e : D.card = C.card - (markedCols C M).card := card_sdiff_of_subset j
  simp at h
  omega




theorem ordinaryMarks (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (c : C = blocks G (X \ R)) (m : Match G M) (mv : verts M ⊆ X) (ok : Score G X M h)
    (gap : R.card ≤ (markedCols C M).card + k) : (markedCols C M).card ≤ (k+1)*h := by
  by_cases ne : (markedCols C M).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨U,u⟩ := ne
  have j := (mem_filter.mp u).1
  have cc : C ⊆ blocks G (X \ R) := c.subset
  obtain ⟨⟨a,v⟩,aU⟩ := markRow m mv cc u
  change Contact M a U at aU
  have rX := (rowBarrier p.1 i).1
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p i
  rw [← r,← c] at cnt fc
  rw [← r] at rX
  have sub (y T) (h : Contact M y T) : Contact G y T := by
    obtain ⟨z,b,d⟩ := h; exact ⟨_,b,d.1,m.sub d.2⟩
  obtain ⟨f,inj,d,_⟩ := diagonalAt p i r c v j (sub _ _ aU)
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
  have cheap : Cheap E W h := by
    intro t ht he
    obtain ⟨F,q,l⟩ := realizeContacts rX c cnt fc (f ∘ t) (inj.comp ht)
      (fun u => ⟨(d _).1,he u⟩) M m
    apply le_trans _ (ok _ q)
    exact countedContacts _ (f ∘ t) Subtype.val Subtype.val_injective.injOn
      (fun _ _ _ w => (mem_sdiff.mp ((memBlocks.mp (cc (d _).1)).1.1 w)).2)
      (fun i _ => i.2) (fun i b => (l _ (mem_filter.mp b).2).2)
  exact project m mv cc id Function.injective_id f all (fun u => (d u).2) sur cheap
    (fun i j => (j i rfl).elim) (fun _ _ h => h) (fun _ _ => sub _ _) gap

theorem portBound (p : Elementary G X) (i : x ∈ X) (r : R = rows G X x)
    (m : PM G (X \ Z) M) (sz : (Z \ R).card ≤ k) (ok : Score G X M h) :
    R.card ≤ (k+1)*h+k := by
  obtain ⟨_,cnt,fc⟩ := elementaryColumns p i
  rw [← r] at cnt fc
  have b := missingOffRows m rfl fc
  rw [cnt] at b
  have t := ordinaryMarks (k := k) p i r rfl m.1 (m.2.subset.trans sdiff_subset) ok (by omega)
  omega

theorem rowBound (p : Elementary G X) (i : x ∈ X) (m : PM G (X \ Z) M)
    (sz : Z.card = 2) (ok : Score G X M h) : (rows G X x).card ≤ 3*h+2 :=
  portBound (k := 2) p i rfl m ((card_le_card sdiff_subset).trans sz.le) ok

theorem holeRowBound (p : Elementary G X) (i : x ∈ X) (m : PM G (X \ Z) M)
    (sz : Z.card = 2) (xZ : x ∈ Z) (ok : Score G X M h) : (rows G X x).card ≤ 2*h+1 := by
  apply portBound (k := 1) p i rfl m _ ok
  have a := card_sdiff_add_card_inter Z (rows G X x)
  have b := card_pos.mpr (show (Z ∩ rows G X x).Nonempty from
    ⟨_,mem_inter.mpr ⟨xZ,mem_insert_self _ _⟩⟩)
  omega

end C3
