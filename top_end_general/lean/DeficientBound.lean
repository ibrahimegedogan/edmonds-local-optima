module
public import GallaiEdmonds

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def nbrs (G : Edges V) (X S : Finset V) := around G S ∩ X

theorem inNbrs : y ∈ nbrs G X S ↔ y ∈ X ∧ ∃ x ∈ S, adj G x y := by
  simp only [nbrs,around,mem_inter,mem_biUnion,memNb,and_comm]

theorem nbrsMono (G : Edges V) (X : Finset V) (s : S ⊆ T) :
    nbrs G X S ⊆ nbrs G X T := by
  intro y l
  obtain ⟨v,x,p,a⟩ := inNbrs.mp l
  exact inNbrs.mpr ⟨v,x,s p,a⟩

theorem matesCount (m : Match G M) (s : S ⊆ verts M) :
    S.card ≤ (nbrs G (verts M) S).card := by
  have w (x) (i : x ∈ S) := matePair m (s i)
  choose f hf using w
  rw [← card_attach (s := S)]
  apply card_le_card_of_injOn (fun x => f x.1 x.2)
  · intro x _
    exact inNbrs.mpr ⟨memV.mpr ⟨_,(hf _ x.2).2,by simp⟩,_,x.2,(hf _ x.2).1⟩
  intro i _ j _ eq
  change f i.1 i.2 = f j.1 j.2 at eq
  have d := m.uniq (hf _ i.2).2 (hf _ j.2).2
    (show f i.1 i.2 ∈ ({i.1,f i.1 i.2} : Finset V) by simp) (by simp [eq])
  have a : i.val ∈ ({j.val,f j.1 j.2} : Finset V) := d ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at a
  exact Subtype.ext (a.resolve_right (by rw [← eq]; exact (hf _ i.2).1.1))

theorem fcSurplus (fc : FC G X) (p : S ⊆ X) (ne : S.Nonempty)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ adj G x y) (big : 1 < X.card) :
    S.card < (nbrs G X S).card := by
  obtain ⟨x,i⟩ := ne
  obtain ⟨z,t,n⟩ := exists_mem_ne big x
  obtain ⟨M,m,v⟩ := fc.2 z t
  obtain ⟨y,a,j⟩ := matePair m (x := x) (by rw [v]; exact mem_erase.mpr ⟨n.symm,p i⟩)
  have q := memV.mpr ⟨_,j,show y ∈ ({x,y} : Finset V) by simp⟩
  rw [v] at q
  have yv := (mem_erase.mp q).2
  obtain ⟨F,f,b⟩ := fc.2 y yv
  have sub : S ⊆ verts F := by
    rw [b]
    exact fun _ l => mem_erase.mpr ⟨fun eq => ind x i _ (eq ▸ l) a,p l⟩
  have c := matesCount f sub
  rw [b,show nbrs G (X.erase y) S = (nbrs G X S).erase y by
    ext u; simp only [inNbrs,mem_erase]; tauto,
    card_erase_of_mem (inNbrs.mpr ⟨yv,x,i,a⟩)] at c
  have := card_pos.mpr (show (nbrs G X S).Nonempty from ⟨_,inNbrs.mpr ⟨yv,x,i,a⟩⟩)
  omega

def Low (G M : Edges V) (X : Finset V) :=
  ∀ z ∈ X, ∀ F, PM G (X.erase z) F → (F ∩ M).card ≤ 1

theorem singleHole (l : Low G M X) (zv : z ∈ X) (m : PM G (X.erase z) M) :
    X.card ≤ 3 := by
  have a := l z zv M m
  rw [inter_self] at a
  have b := m.1.count
  rw [m.2,card_erase_of_mem zv] at b
  omega

theorem fcDeleteTwo (fc : FC G X) (p : x ∈ X) (q : y ∈ X) (d : x ≠ y) :
    (X \ {x,y}).card = 2*nu (inside G (X \ {x,y})) + 1 := by
  obtain ⟨M,m⟩ := fc.2 x p
  have a := m.1.count
  have b := deletedLower G (X.erase x) {y}
  rw [← (pmMax m).size,card_singleton,show X.erase x \ {y} = X \ {x,y} by
    ext t; simp; tauto] at b
  rw [m.2,card_erase_of_mem p] at a
  obtain ⟨F,f⟩ := maximum (inside G (X \ {x,y}))
  have t := card_le_card (insideIff.mp f.toMatch).2
  rw [f.count,f.size] at t
  have k := fcParity fc
  have r := card_le_card (show ({x,y} : Finset V) ⊆ X by simp [insert_subset_iff,p,q])
  rw [card_pair d] at r
  rw [card_sdiff_of_subset (by simp [insert_subset_iff,p,q] : ({x,y} : Finset V) ⊆ X),
    card_pair d] at t ⊢
  omega

theorem restorePair (a : adj G x y) (p : x ∈ X) (q : y ∈ X)
    (k : (X \ {x,y}).card = 2*nu (inside G (X \ {x,y})) + 1)
    (m : MaxM (inside G (X \ {x,y})) F) :
    ∃ z ∈ X, PM G (X.erase z) (insert {x,y} F) := by
  obtain ⟨f,s⟩ := insideIff.mp m.toMatch
  obtain ⟨r,_,t⟩ := plusEdge f a (fun j => (mem_sdiff.mp (s j)).2 (by simp))
    (fun j => (mem_sdiff.mp (s j)).2 (by simp))
  have eq : (X \ {x,y}) \ verts F = X \ verts (insert {x,y} F) := by
    rw [t]; ext w; simp; tauto
  have h : ((X \ {x,y}) \ verts F).card = 1 := by
    rw [card_sdiff_of_subset s,f.count,m.size,k]; omega
  rw [eq] at h
  obtain ⟨z,u⟩ := card_eq_one.mp h
  have zv := (mem_sdiff.mp (u.symm ▸ mem_singleton_self z : z ∈ X \ verts (insert {x,y} F))).1
  have sub : verts (insert {x,y} F) ⊆ X := by
    rw [t]; exact insert_subset p (insert_subset q (s.trans sdiff_subset))
  refine ⟨z,zv,r,?_⟩
  ext w
  have hw := show w ∈ X \ verts (insert {x,y} F) ↔ w ∈ ({z} : Finset V) by rw [u]
  simp only [mem_sdiff,mem_singleton] at hw
  simp only [mem_erase]
  grind


theorem residualD (fc : FC G X) (w : Match G M) (s : verts M ⊆ X) (l : Low G M X)
    (a : adj G x y) (i : ({x,y} : Finset V) ∈ M) :
    Dset G (X \ {x,y}) ⊆ X \ verts M := by
  intro t j
  obtain ⟨tr,F,f,u⟩ := mem_filter.mp j
  obtain ⟨tx,te⟩ := mem_sdiff.mp tr
  refine mem_sdiff.mpr ⟨tx,?_⟩
  intro tm
  obtain ⟨r,b,h⟩ := matePair w tm
  have ne : ({t,r} : Finset V) ≠ {x,y} := fun eq => te (eq ▸ mem_insert_self _ _)
  have rv : r ∈ X \ ({x,y} : Finset V) := mem_sdiff.mpr
    ⟨s (memV.mpr ⟨_,h,by simp⟩),fun o => ne (w.uniq h i (by simp) o)⟩
  have br := adjInside.mpr ⟨b,tr,rv⟩
  have fr : FreeAt (inside G (X \ {x,y})) t ∅ := ⟨_,f,u,empty_subset _⟩
  obtain ⟨_,_,L,g,_,c⟩ := walkStep br fr (by simp [verts])
  have p := s (memV.mpr ⟨_,i,mem_insert_self _ _⟩)
  have q := s (memV.mpr ⟨_,i,show y ∈ ({x,y} : Finset V) by simp⟩)
  obtain ⟨z,d,o⟩ := restorePair a p q (fcDeleteTwo fc p q a.1) g
  exact ne (card_le_one.mp (l z d _ o) _ (mem_inter.mpr
    ⟨mem_insert_of_mem (c (mem_insert_self _ _)),h⟩) _ (mem_inter.mpr ⟨mem_insert_self _ _,i⟩))

theorem countBlocks (G : Edges V) (X : Finset V) : (blocks G X).card ≤ X.card := by
  have w (U) (i : U ∈ blocks G X) : ∃ x, x ∈ U := (memBlocks.mp i).2.1
  choose f hf using w
  rw [← card_attach]
  apply card_le_card_of_injOn (fun i => f _ i.2)
  · exact fun i _ => (memBlocks.mp i.2).1.1 (hf _ i.2)
  intro i _ j _ e
  change f i.1 i.2 = f j.1 j.2 at e
  exact Subtype.ext (blockEqual (memBlocks.mp i.2) (memBlocks.mp j.2)
    (hf _ i.2) (e.symm ▸ hf _ j.2))

theorem residualTight (fc : FC G X) (w : Match G M) (s : verts M ⊆ X) (l : Low G M X)
    (ind : ∀ t ∈ X \ verts M, ∀ v ∈ X \ verts M, ¬adj G t v)
    (sur : ∀ U ⊆ X \ verts M, U.Nonempty → U.card < (nbrs G X U).card)
    (i : e ∈ M) :
    ∃ S ⊆ X \ verts M, e ⊆ nbrs G X S ∧ (nbrs G X S).card ≤ S.card + 1 := by
  obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp (w.two _ i)
  have a : adj G x y := ⟨d,w.sub i⟩
  have p := s (memV.mpr ⟨_,i,mem_insert_self _ _⟩)
  have q := s (memV.mpr ⟨_,i,show y ∈ ({x,y} : Finset V) by simp⟩)
  let R := X \ ({x,y} : Finset V)
  let D := Dset G R
  have c : R.card = 2*nu (inside G R)+1 := fcDeleteTwo fc p q d
  have cnt := gallaiCount G R
  have cb := countBlocks G D
  change (blocks G D).card = _ at cnt
  have h : (Bset G R).card + 1 ≤ D.card := by omega
  have ds : D ⊆ X \ verts M := residualD fc w s l a i
  have u := sur D ds (card_pos.mp (by omega))
  have sub : nbrs G X D ⊆ Bset G R ∪ ({x,y} : Finset V) := by
    intro v j
    by_cases k : v ∈ ({x,y} : Finset V)
    · exact mem_union_right _ k
    have r : v ∈ R := mem_sdiff.mpr ⟨(mem_inter.mp j).2,k⟩
    by_cases g : v ∈ D
    · obtain ⟨_,t,td,tv⟩ := inNbrs.mp j
      exact (ind t (ds td) v (ds g) tv).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp j).1,r⟩,g⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_pair d] at bound
  have eq : nbrs G X D = Bset G R ∪ ({x,y} : Finset V) :=
    eq_of_subset_of_card_le sub ((card_union_le _ _).trans (by rw [card_pair d]; omega))
  exact ⟨D,ds,by rw [eq]; exact subset_union_right,by omega⟩


theorem tightCover (sur : ∀ U ⊆ T, U.Nonempty → U.card < (nbrs G X U).card)
    (can : ∀ e ∈ M, ∃ S ⊆ T, e ⊆ nbrs G X S ∧ (nbrs G X S).card ≤ S.card + 1) :
    ∃ S ⊆ T, verts M ⊆ nbrs G X S ∧ (nbrs G X S).card ≤ 2*S.card := by
  induction M using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp [verts],by simp [nbrs,around]⟩
  | @insert e M _ ih =>
    obtain ⟨S,p,r,c⟩ := ih (fun f j => can f (mem_insert_of_mem j))
    obtain ⟨U,q,v,b⟩ := can e (mem_insert_self _ _)
    have j : nbrs G X (S ∪ U) = nbrs G X S ∪ nbrs G X U := by
      ext y
      simp only [inNbrs,mem_union]
      grind
    refine ⟨S ∪ U,union_subset p q,?_,?_⟩
    · rw [j]
      intro x h
      obtain ⟨f,k,l⟩ := memV.mp h
      rcases mem_insert.mp k with rfl|a
      · exact mem_union_right _ (v l)
      exact mem_union_left _ (r (memV.mpr ⟨f,a,l⟩))
    rw [j]
    have i := card_union_add_card_inter S U
    have t := card_union_add_card_inter (nbrs G X S) (nbrs G X U)
    by_cases non : (S ∩ U).Nonempty
    · have sub : nbrs G X (S ∩ U) ⊆ nbrs G X S ∩ nbrs G X U :=
        subset_inter (nbrsMono _ _ inter_subset_left) (nbrsMono _ _ inter_subset_right)
      have h := (sur _ (inter_subset_left.trans p) non).trans_le (card_le_card sub)
      have := card_le_card (show S ∩ U ⊆ U from inter_subset_right)
      omega
    rw [not_nonempty_iff_eq_empty.mp non,card_empty] at i
    by_cases u : U.Nonempty
    · have := card_pos.mpr u
      omega
    rw [not_nonempty_iff_eq_empty.mp u]
    simpa [nbrs,around] using c

theorem threeIndependent (m : Match G M) (s : verts M ⊆ X) (l : Low G M X)
    (holes : (X \ verts M).card = 3) (big : 2 ≤ M.card) :
    ∀ x ∈ X \ verts M, ∀ y ∈ X \ verts M, ¬adj G x y := by
  intro x p y q a
  obtain ⟨f,c,v⟩ := plusEdge m a (mem_sdiff.mp p).2 (mem_sdiff.mp q).2
  have sub : verts (insert {x,y} M) ⊆ X := by
    rw [v]
    exact insert_subset (mem_sdiff.mp p).1 (insert_subset (mem_sdiff.mp q).1 s)
  have h : (X \ verts (insert {x,y} M)).card = 1 := by
    rw [card_sdiff_of_subset s,m.count] at holes
    rw [card_sdiff_of_subset sub,f.count,c]; omega
  obtain ⟨z,t⟩ := card_eq_one.mp h
  have u := mem_sdiff.mp (t.symm ▸ mem_singleton_self z : z ∈ X \ verts (insert {x,y} M))
  have pm : PM G (X.erase z) (insert {x,y} M) := by
    refine ⟨f,eq_of_subset_of_card_le
      (fun w i => mem_erase.mpr ⟨fun eq => u.2 (eq ▸ i),sub i⟩) ?_⟩
    rw [card_sdiff_of_subset s,m.count] at holes
    rw [card_erase_of_mem u.1,f.count,c]; omega
  have d := l z u.1 _ pm
  rw [inter_eq_right.mpr (subset_insert _ _)] at d
  omega

theorem threeHoles (fc : FC G X) (m : Match G M) (s : verts M ⊆ X) (l : Low G M X)
    (holes : (X \ verts M).card = 3) : M.card ≤ 3 ∧ X.card ≤ 9 := by
  have hc := holes
  rw [card_sdiff_of_subset s,m.count] at hc
  by_cases big : 2 ≤ M.card
  · have ind := threeIndependent m s l holes big
    have sur (U) (p : U ⊆ X \ verts M) (ne : U.Nonempty) : U.card < (nbrs G X U).card :=
      fcSurplus fc (p.trans sdiff_subset) ne (fun x i y j => ind x (p i) y (p j)) (by omega)
    obtain ⟨S,r,t,u⟩ := tightCover sur (fun _ i => residualTight fc m s l ind sur i)
    have a := card_le_card t
    rw [m.count] at a
    have := card_le_card r
    omega
  omega

theorem deficientRegionSize {b d k : ℕ} (dmax : d ≤ 96) (rows : b ≤ d + 5) (cnt : k = b+d)
    (small : ∀ Q ∈ A, Q.card ≤ 23) (cols : A.card = k) :
    b + (verts A).card ≤ 4632 := by
  have h : (verts A).card ≤ ∑ Q ∈ A, Q.card := card_biUnion_le
  have t := h.trans (sum_le_sum small)
  rw [sum_const_nat (m := 23) (fun _ _ => rfl),cols] at t
  omega

end General
