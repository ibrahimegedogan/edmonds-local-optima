module
public import TwinsDeficiency
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def inside (G : Edges V) (X : Finset V) := G.filter fun e => e ⊆ X
def PM (G : Edges V) (X : Finset V) (F : Edges V) := Match G F ∧ verts F = X
def HasPM (G : Edges V) (X : Finset V) := ∃ F, PM G X F
def FC (G : Edges V) (X : Finset V) := X.Nonempty ∧ ∀ x ∈ X, HasPM G (X.erase x)
def Ex (G : Edges V) (x : V) := ∃ F, MaxM G F ∧ x ∉ verts F
def Dset (G : Edges V) (X : Finset V) := X.filter (Ex (inside G X))
def around (G : Edges V) (X : Finset V) := X.biUnion (nb G)
def Bset (G : Edges V) (X : Finset V) := (around G (Dset G X) ∩ X) \ Dset G X
def Cset (G : Edges V) (X : Finset V) := X \ (Dset G X ∪ Bset G X)

theorem insideIff : Match (inside G X) M ↔ Match G M ∧ verts M ⊆ X := by
  refine ⟨fun m => ⟨m.mono (filter_subset _ _),?_⟩,?_⟩
  · intro x t
    obtain ⟨e,i,j⟩ := memV.mp t
    exact (mem_filter.mp (m.sub i)).2 j
  rintro ⟨m,t⟩
  exact ⟨fun e i => mem_filter.mpr ⟨m.sub i,fun _ j => t (memV.mpr ⟨e,i,j⟩)⟩,m.two,m.uniq⟩

theorem adjInside : adj (inside G X) x y ↔ adj G x y ∧ x ∈ X ∧ y ∈ X := by
  simp only [adj,inside,mem_filter,insert_subset_iff,singleton_subset_iff]
  tauto

theorem joinVerts (M F : Edges V) : verts (M ∪ F) = verts M ∪ verts F := by
  ext x
  simp only [memV,mem_union]
  grind

theorem eraseVertex (m : Match G M) (i : e ∈ M) (u : x ∈ e) :
    x ∉ verts (M.erase e) := by
  intro t
  obtain ⟨f,p,q⟩ := memV.mp t
  exact (mem_erase.mp p).1 (m.uniq (mem_erase.mp p).2 i q u)

theorem plusEdge (m : Match G M) (a : adj G x y) (u : x ∉ verts M) (v : y ∉ verts M) :
    Match G (insert {x,y} M) ∧ (insert ({x,y} : Finset V) M).card = M.card + 1 ∧
    verts (insert {x,y} M) = insert x (insert y (verts M)) := by
  have d : Disjoint (verts {{x,y}}) (verts M) := by simp [verts,disjoint_left] at u v ⊢; grind
  have k := (singleEdge a).merge m d
  rw [singleton_union] at k
  refine ⟨k,card_insert_of_notMem (fun h => u (memV.mpr ⟨_,h,by simp⟩)),?_⟩
  simp [verts]

theorem exFree (m : MaxM G M) (a : adj G x y) (u : x ∉ verts M) :
    y ∈ verts M := by
  by_contra v
  obtain ⟨t,p,_⟩ := plusEdge m.toMatch a u v
  have := t.le
  rw [p,m.size] at this
  omega

theorem shiftHole (m : MaxM G M) (a : adj G x y) (u : x ∉ verts M)
    (i : e ∈ M) (j : y ∈ e) (k : z ∈ e) (n : z ≠ y) :
    MaxM G (insert {x,y} (M.erase e)) ∧ z ∉ verts (insert {x,y} (M.erase e)) := by
  obtain ⟨t,p,v⟩ := plusEdge (m.part (erase_subset e M)) a
    (fun h => u (vmono (erase_subset _ _) h)) (eraseVertex m.toMatch i j)
  refine ⟨⟨t,?_⟩,?_⟩
  · rw [p,card_erase_of_mem i,← m.size]
    have := card_pos.mpr (show M.Nonempty from ⟨_,i⟩)
    omega
  have r : z ≠ x := fun q => u (memV.mpr ⟨_,i,q ▸ k⟩)
  rw [v]
  simp [r,n,eraseVertex m.toMatch i k]

theorem pmMax (p : PM G X M) : MaxM (inside G X) M := by
  have m := insideIff.mpr ⟨p.1,p.2.subset⟩
  obtain ⟨F,f⟩ := maximum (inside G X)
  have b := card_le_card (insideIff.mp f.toMatch).2
  have h := p.1.count
  rw [p.2] at h
  rw [f.count,f.size,h] at b
  exact ⟨m,le_antisymm m.le (by omega)⟩

theorem fcInternal (a : FC G X) (e : adj G x y) (p : x ∈ X) (q : y ∈ X) :
    ∃ z ∈ X, ∃ F, PM G (X.erase z) F ∧ ({x,y} : Finset V) ∈ F := by
  obtain ⟨M,m,r⟩ := a.2 x p
  have v : y ∈ verts M := by rw [r]; exact mem_erase.mpr ⟨e.1.symm,q⟩
  obtain ⟨f,i,t⟩ := memV.mp v
  obtain ⟨z,k,n⟩ := exists_mem_ne (show 1 < f.card by rw [m.two _ i]; decide) y
  have zm := memV.mpr ⟨_,i,k⟩
  rw [r] at zm
  obtain ⟨zx,zx'⟩ := mem_erase.mp zm
  have insideX : Match (inside G X) M := insideIff.mpr ⟨m,by rw [r]; apply erase_subset⟩
  have maxX : MaxM (inside G X) M := by
    obtain ⟨F,h⟩ := maximum (inside G X)
    have c := card_le_card (insideIff.mp h.toMatch).2
    have b := m.count
    rw [r,card_erase_of_mem p] at b
    rw [h.count,h.size] at c
    exact ⟨insideX,le_antisymm insideX.le (by omega)⟩
  obtain ⟨w,b⟩ := shiftHole maxX (adjInside.mpr ⟨e,p,q⟩) (by simp [r]) i t k n
  obtain ⟨l,h⟩ := insideIff.mp w.toMatch
  refine ⟨z,zx',_,⟨l,eq_of_subset_of_card_le (fun j u =>
    mem_erase.mpr ⟨fun eq => b (eq ▸ u),h u⟩) ?_⟩,mem_insert_self _ _⟩
  have c := m.count
  rw [r,card_erase_of_mem p] at c
  rw [card_erase_of_mem zx',l.count,w.size,← maxX.size,c]

theorem exchangeTwo (m : MaxM G M) (u : x ∉ verts M) (v : y ∉ verts M)
    (yz : x ≠ y) (zex : Ex G z) : ∃ F, MaxM G F ∧ z ∉ verts F ∧ (x ∉ verts F ∨ y ∉ verts F) := by
  by_cases zv : z ∈ verts M
  · obtain ⟨N,n,zn⟩ := zex
    obtain ⟨e,i,j⟩ := memV.mp zv
    let J := M.erase e
    have jm : Match G J := m.part (erase_subset _ _)
    have pos := card_pos.mpr (show M.Nonempty from ⟨_,i⟩)
    have cj : J.card+1 = nu G := by unfold J; rw [card_erase_of_mem i,← m.size]; omega
    obtain ⟨A,o,a⟩ := more n.toMatch jm (by rw [n.size]; omega)
    let L := J \ hit J A
    have ls : L ⊆ M := (sdiff_subset.trans (erase_subset _ _))
    have d : Disjoint (verts L) (verts A) := by
      apply disjoint_left.mpr
      intro b l r
      obtain ⟨f,p,q⟩ := memV.mp l
      exact (mem_sdiff.mp p).2 (mem_filter.mpr ⟨(mem_sdiff.mp p).1,b,q,r⟩)
    have t := (jm.part (show L ⊆ J from sdiff_subset)).merge a.valid d
    have eq : (L ∪ A).card = nu G := by
      rw [card_union_of_disjoint ((a.newEdges jm).symm.mono_left sdiff_subset)]
      change L.card + A.card = nu G
      have h : L.card = J.card - (hit J A).card := card_sdiff_of_subset (hitSub _ _)
      have := card_le_card (hitSub J A)
      have := a.balance
      omega
    have hj : e ∈ hit M A := by
      by_contra bad
      have sub : hit M A ⊆ hit J A := by
        intro f r
        obtain ⟨k,l⟩ := mem_filter.mp r
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e' => bad (e' ▸ r),k⟩,l⟩
      obtain ⟨B,_,b⟩ := extract a.valid ((card_le_card sub).trans_lt a.gain)
      exact (Nat.lt_irrefl _) ((m.localAt B.card).2 _ b)
    obtain ⟨_,p,pb,pa⟩ := mem_filter.mp hj
    refine ⟨_,⟨t,eq⟩,?_,?_⟩
    · rw [joinVerts]
      exact fun q => (mem_union.mp q).elim
        (fun l => eraseVertex m.toMatch i j (vmono (show L ⊆ J from sdiff_subset) l))
        (fun r => zn (vmono o r))
    by_contra! w
    rw [joinVerts] at w
    have xa := (mem_union.mp w.1).resolve_left (fun r => u (vmono ls r))
    have ya := (mem_union.mp w.2).resolve_left (fun r => v (vmono ls r))
    have px : x ≠ p := fun q => u (memV.mpr ⟨_,i,q.symm ▸ pb⟩)
    have py : y ≠ p := fun q => v (memV.mpr ⟨_,i,q.symm ▸ pb⟩)
    have sub : ({x,y,p} : Finset V) ⊆ verts A \ verts J := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
      exact ⟨⟨xa,fun q => u (vmono (erase_subset _ _) q)⟩,
        ⟨ya,fun q => v (vmono (erase_subset _ _) q)⟩,pa,eraseVertex m.toMatch i pb⟩
    have bad := (card_le_card sub).trans_eq (a.ends jm)
    simp [yz,px,py] at bad
  exact ⟨M,m,zv,.inl u⟩


theorem eraseMatch (m : MaxM (inside G X) M)
    (i : e ∈ M) (j : x ∈ e) :
    Match (inside G (X.erase x)) (M.erase e) ∧ (M.erase e).card+1 = nu (inside G X) := by
  obtain ⟨q,s⟩ := insideIff.mp m.toMatch
  have p := card_pos.mpr (show M.Nonempty from ⟨_,i⟩)
  refine ⟨insideIff.mpr ⟨q.part (erase_subset _ _),fun y l => mem_erase.mpr
    ⟨fun eq => eraseVertex q i j (eq ▸ l),s (vmono (erase_subset _ _) l)⟩⟩,?_⟩
  rw [card_erase_of_mem i,← m.size]
  omega

theorem essential (p : x ∈ X) (b : x ∉ Dset G X) :
    nu (inside G (X.erase x)) + 1 = nu (inside G X) := by
  obtain ⟨M,m⟩ := maximum (inside G X)
  have t : x ∈ verts M := by_contra fun u => b (mem_filter.mpr ⟨p,M,m,u⟩)
  obtain ⟨e,i,j⟩ := memV.mp t
  obtain ⟨q,s⟩ := eraseMatch m i j
  obtain ⟨F,f⟩ := maximum (inside G (X.erase x))
  obtain ⟨w,h⟩ := insideIff.mp f.toMatch
  have u : Match (inside G X) F := insideIff.mpr ⟨w,h.trans (erase_subset _ _)⟩
  have bad : F.card ≠ nu (inside G X) :=
    fun a => b (mem_filter.mpr ⟨p,F,⟨u,a⟩,fun v => (mem_erase.mp (h v)).1 rfl⟩)
  have := q.le
  have := u.le
  have := f.size
  omega

theorem exposeBack (i : x ∈ X) (k : x ∉ Dset G X) (yv : y ∈ X)
    (ne : y ≠ x) (l : adj G x z) (v : z ∈ X) (a : z ≠ y)
    (m : MaxM (inside G (X.erase x)) M) (u : y ∉ verts M) (w : z ∉ verts M) :
    y ∈ Dset G X := by
  obtain ⟨g,b⟩ := insideIff.mp m.toMatch
  have t : Match (inside G X) M := insideIff.mpr ⟨g,b.trans (erase_subset _ _)⟩
  obtain ⟨c,r,h⟩ := plusEdge t (adjInside.mpr ⟨l,i,v⟩)
    (fun q => (mem_erase.mp (b q)).1 rfl) w
  rw [m.size,essential i k] at r
  exact mem_filter.mpr ⟨yv,_,⟨c,r⟩,by rw [h]; simp [ne,a.symm,u]⟩

theorem deleteBoundary (b : x ∈ Bset G X) : Dset G (X.erase x) = Dset G X := by
  obtain ⟨i,k⟩ := mem_sdiff.mp b
  obtain ⟨p,xv⟩ := mem_inter.mp i
  obtain ⟨z,zd,l⟩ := mem_biUnion.mp p
  have xz := adjSym (memNb.mp l)
  obtain ⟨zv,N,n,zn⟩ := mem_filter.mp zd
  have dec := essential xv k
  ext y
  constructor
  · intro q
    obtain ⟨j,ex⟩ := mem_filter.mp q
    obtain ⟨ne,yv⟩ := mem_erase.mp j
    by_cases zy : z = y
    · exact zy ▸ zd
    have xn := exFree n (adjInside.mpr ⟨adjSym xz,zv,xv⟩) zn
    obtain ⟨e,t,r⟩ := memV.mp xn
    obtain ⟨w,g,d⟩ := exists_mem_ne (show 1 < e.card by rw [n.two _ t]; decide) x
    have wx := (insideIff.mp n.toMatch).2 (memV.mpr ⟨_,t,g⟩)
    have eq : ({x,w} : Finset V) = e := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,r,g]) (by rw [n.two _ t,card_pair d.symm])
    have xw : adj G x w := adjInside.mp (show adj (inside G X) x w from
      ⟨d.symm,eq.symm ▸ n.sub t⟩) |>.1
    by_cases wy : w = y
    · obtain ⟨c,u⟩ := shiftHole n (adjInside.mpr ⟨adjSym xz,zv,xv⟩) zn t r g d
      exact wy ▸ (show w ∈ Dset G X from mem_filter.mpr ⟨wx,_,c,u⟩)
    obtain ⟨a,s⟩ := eraseMatch n t r
    have mx : MaxM (inside G (X.erase x)) (N.erase e) := ⟨a,by omega⟩
    have wz : z ≠ w := fun eq => zn (memV.mpr ⟨_,t,eq.symm ▸ g⟩)
    obtain ⟨F,f,u,h⟩ := exchangeTwo mx (fun h => zn (vmono (erase_subset _ _) h))
      (eraseVertex n.toMatch t g) wz ex
    exact h.elim (exposeBack xv k yv ne xz zv zy f u)
      (exposeBack xv k yv ne xw wx wy f u)
  intro t
  obtain ⟨j,M,m,u⟩ := mem_filter.mp t
  have xn : x ∈ verts M := by_contra fun v => k (mem_filter.mpr ⟨xv,M,m,v⟩)
  obtain ⟨e,r,g⟩ := memV.mp xn
  obtain ⟨a,s⟩ := eraseMatch m r g
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => u (e.symm ▸ xn),j⟩,_,
    ⟨a,by omega⟩,fun h => u (vmono (erase_subset _ _) h)⟩

theorem stripRows (G : Edges V) (X : Finset V) :
    Dset G (X \ Bset G X) = Dset G X ∧
    nu (inside G (X \ Bset G X)) + (Bset G X).card = nu (inside G X) := by
  by_cases e : Bset G X = ∅
  · simp [e]
  obtain ⟨x,i⟩ := ne_empty_iff_nonempty.mp e
  have d := deleteBoundary i
  have b : Bset G (X.erase x) = (Bset G X).erase x := by
    unfold Bset
    rw [d]
    ext v
    simp only [mem_sdiff,mem_inter,mem_erase]
    tauto
  have q := mem_sdiff.mp i
  have p := (mem_inter.mp q.1).2
  have a : X.erase x \ Bset G (X.erase x) = X \ Bset G X := by
    rw [b]
    ext v
    simp only [mem_erase,mem_sdiff]
    grind
  have t := stripRows G (X.erase x)
  rw [a,d,b,card_erase_of_mem i] at t
  have := essential p q.2
  have := card_pos.mpr (show (Bset G X).Nonempty from ⟨x,i⟩)
  exact ⟨t.1,by omega⟩
termination_by X.card
decreasing_by exact card_lt_card (erase_ssubset p)

def Closed (G : Edges V) (X U : Finset V) :=
  U ⊆ X ∧ ∀ x ∈ U, ∀ y ∈ X, adj G x y → y ∈ U

def Connected (G : Edges V) (U : Finset V) :=
  U.Nonempty ∧ ∀ T, Closed G U T → T.Nonempty → T = U

def Block (G : Edges V) (X U : Finset V) := Closed G X U ∧ Connected G U

def blocks (G : Edges V) (X : Finset V) := X.powerset.filter (Block G X)

theorem memBlocks : U ∈ blocks G X ↔ Block G X U :=
  mem_filter.trans ⟨And.right, fun h => ⟨mem_powerset.mpr h.1.1,h⟩⟩

theorem blockExists (G : Edges V) (p : x ∈ X) : ∃ U ∈ blocks G X, x ∈ U := by
  let P := X.powerset.filter fun S => x ∈ S ∧ Closed G X S
  have u : X ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,p,Subset.rfl,fun _ _ _ t _ => t⟩
  obtain ⟨U,h,low⟩ := exists_min_image P card ⟨X,u⟩
  obtain ⟨_,a,b⟩ := mem_filter.mp h
  refine ⟨U,memBlocks.mpr ⟨b,⟨x,a⟩,?_⟩,a⟩
  intro T c nz
  by_cases w : x ∈ T
  · exact eq_of_subset_of_card_le c.1 (low T (mem_filter.mpr
      ⟨mem_powerset.mpr (c.1.trans b.1),w,c.1.trans b.1,
        fun i j k l m => c.2 i j k (b.2 i (c.1 j) k l m) m⟩))
  have sub : U \ T ⊆ X := sdiff_subset.trans b.1
  have t : U \ T ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sub,mem_sdiff.mpr ⟨a,w⟩,sub,?_⟩
    intro i j k l m
    obtain ⟨y,z⟩ := mem_sdiff.mp j
    exact mem_sdiff.mpr ⟨b.2 _ y _ l m,fun r => z (c.2 _ r _ y (adjSym m))⟩
  have := low _ t
  rw [card_sdiff_of_subset c.1] at this
  have := card_pos.mpr nz
  have := card_le_card c.1
  omega

theorem blockEqual (a : Block G X S) (b : Block G X T) (xS : x ∈ S) (xT : x ∈ T) : S = T := by
  have w := a.2.2 (S ∩ T) ⟨inter_subset_left,fun _ p _ q r =>
    mem_inter.mpr ⟨q,b.1.2 _ (mem_inter.mp p).2 _ (a.1.1 q) r⟩⟩ ⟨x,mem_inter.mpr ⟨xS,xT⟩⟩
  have v := b.2.2 (S ∩ T) ⟨inter_subset_right,fun _ p _ q r =>
    mem_inter.mpr ⟨a.1.2 _ (mem_inter.mp p).1 _ (b.1.1 q) r,q⟩⟩ ⟨x,mem_inter.mpr ⟨xS,xT⟩⟩
  exact w.symm.trans v

theorem blockUnion (G : Edges V) (X : Finset V) : verts (blocks G X) = X := by
  ext x
  rw [memV]
  exact ⟨fun ⟨_,i,j⟩ => (memBlocks.mp i).1.1 j,blockExists G⟩

theorem restrictClosed (m : Match (inside G X) M) (c : Closed G X U) :
    ∃ F, Match G F ∧ verts F = verts M ∩ U := by
  let F := M.filter fun e => e ⊆ U
  obtain ⟨g,r⟩ := insideIff.mp m
  refine ⟨F,g.part (filter_subset _ _),?_⟩
  ext x
  constructor
  · intro t
    obtain ⟨e,i,j⟩ := memV.mp t
    exact mem_inter.mpr ⟨memV.mpr ⟨_,(mem_filter.mp i).1,j⟩,(mem_filter.mp i).2 j⟩
  intro t
  obtain ⟨a,b⟩ := mem_inter.mp t
  obtain ⟨e,i,j⟩ := memV.mp a
  refine memV.mpr ⟨e,mem_filter.mpr ⟨i,?_⟩,j⟩
  intro y q
  by_cases n : x = y
  · exact n ▸ b
  have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le (by simp [insert_subset_iff,j,q])
    (by rw [g.two e i,card_pair n])
  exact c.2 _ b _ (r (memV.mpr ⟨_,i,q⟩)) ⟨n,eq.symm ▸ g.sub i⟩


theorem blockSingle (c : Connected G U) (d : U ⊆ Dset G X) (m : MaxM (inside G X) M)
    (p : x ∈ U) (q : x ∉ verts M) : U.erase x ⊆ verts M := by
  let P := fun t => ∃ F, MaxM (inside G X) F ∧ x ∉ verts F ∧ t ∉ verts F
  let S := U.filter fun t => t = x ∨ ¬ P t
  have cl : Closed G U S := by
    refine ⟨filter_subset _ _,?_⟩
    intro a i b j l
    obtain ⟨au,ab⟩ := mem_filter.mp i
    have e := adjInside.mpr ⟨l,(mem_filter.mp (d au)).1,(mem_filter.mp (d j)).1⟩
    refine mem_filter.mpr ⟨j,or_iff_not_imp_left.mpr ?_⟩
    rintro ne ⟨F,f,u,v⟩
    rcases ab with rfl | r
    · exact v (exFree f e u)
    obtain ⟨N,n,w,ux⟩ := exchangeTwo f u v (Ne.symm ne) (mem_filter.mp (d au)).2
    exact ux.elim (fun h => r ⟨N,n,h,w⟩) (fun h => h (exFree n e w))
  have eq := c.2 S cl ⟨x,mem_filter.mpr ⟨p,Or.inl rfl⟩⟩
  intro z t
  obtain ⟨ne,u⟩ := mem_erase.mp t
  have b : z ∈ S := eq.symm ▸ u
  exact by_contra fun bad => (mem_filter.mp b).2.resolve_left ne ⟨M,m,q,bad⟩

theorem closedD (G : Edges V) (X : Finset V) : Closed G (X \ Bset G X) (Dset G X) := by
  constructor
  · exact fun _ l => mem_sdiff.mpr ⟨(mem_filter.mp l).1,fun h => (mem_sdiff.mp h).2 l⟩
  intro x p y q e
  exact by_contra fun h => (mem_sdiff.mp q).2 (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,p,memNb.mpr e⟩,(mem_sdiff.mp q).1⟩,h⟩)

theorem closedTrans (a : Closed G X S) (b : Closed G S U) : Closed G X U :=
  ⟨b.1.trans a.1,fun x i y j l => b.2 x i y (a.2 _ (b.1 i) _ j l) l⟩

theorem closedRest (a : Closed G X S) : Closed G X (X \ S) := by
  refine ⟨sdiff_subset,?_⟩
  intro x p y q e
  exact mem_sdiff.mpr ⟨q,fun t => (mem_sdiff.mp p).2 (a.2 y t x (mem_sdiff.mp p).1 (adjSym e))⟩

theorem gallaiFC (b : Block G (Dset G X) U) : FC G U := by
  refine ⟨b.2.1,?_⟩
  intro x p
  have d := b.1.1.trans (stripRows G X).1.symm.subset
  obtain ⟨_,M,m,u⟩ := mem_filter.mp (d p)
  obtain ⟨F,f,l⟩ := restrictClosed m.toMatch (closedTrans (closedD G X) b.1)
  refine ⟨_,f,l.trans (Subset.antisymm ?_ ?_)⟩
  · intro y q
    obtain ⟨a,t⟩ := mem_inter.mp q
    exact mem_erase.mpr ⟨fun r => u (r ▸ a),t⟩
  exact subset_inter (blockSingle b.2 d m p u) (erase_subset _ _)

theorem gallaiC (G : Edges V) (X : Finset V) : HasPM G (Cset G X) := by
  have e : Cset G X = (X \ Bset G X) \ Dset G X := by
    ext a
    simp only [Cset,mem_sdiff,mem_union]
    tauto
  rw [e]
  obtain ⟨M,m⟩ := maximum (inside G (X \ Bset G X))
  obtain ⟨F,f,w⟩ := restrictClosed m.toMatch (closedRest (closedD G X))
  refine ⟨F,f,w.trans (inter_eq_right.mpr ?_)⟩
  intro x p
  exact by_contra fun t => (mem_sdiff.mp p).2 ((stripRows G X).1.subset
    (mem_filter.mpr ⟨(mem_sdiff.mp p).1,M,m,t⟩))

def oddBlocks (G : Edges V) (X : Finset V) := (blocks G X).filter fun U => U.card % 2 = 1

theorem fcParity (a : FC G U) : U.card % 2 = 1 := by
  obtain ⟨x,u⟩ := a.1
  obtain ⟨M,m,t⟩ := a.2 x u
  rw [← card_erase_add_one u,← t,m.count]
  omega

theorem meetsOdd (m : Match (inside G X) M) (c : Closed G X U) (odd : U.card % 2 = 1) :
    (U \ verts M).Nonempty := by
  obtain ⟨F,f,t⟩ := restrictClosed m c
  by_contra bad
  have sub : U ⊆ verts M := by
    intro x p
    exact by_contra fun q => bad ⟨_,mem_sdiff.mpr ⟨p,q⟩⟩
  rw [inter_eq_right.mpr sub] at t
  rw [← t,f.count] at odd
  omega

theorem oddHole (m : Match (inside G X) M) :
    (oddBlocks G X).card ≤ (X \ verts M).card := by
  have w (U) (i : U ∈ oddBlocks G X) : ∃ x, x ∈ U \ verts M :=
    meetsOdd m (memBlocks.mp (mem_filter.mp i).1).1 (mem_filter.mp i).2
  choose f hf using w
  rw [← card_attach (s := oddBlocks G X)]
  apply card_le_card_of_injOn (fun i => f _ i.2)
  · intro i _
    have b := (memBlocks.mp (mem_filter.mp i.2).1).1.1
    obtain ⟨u,v⟩ := mem_sdiff.mp (hf i.1 i.2)
    exact mem_sdiff.mpr ⟨b u,v⟩
  intro i _ j _ e
  change f i.1 i.2 = f j.1 j.2 at e
  apply Subtype.ext
  exact blockEqual (memBlocks.mp (mem_filter.mp i.2).1) (memBlocks.mp (mem_filter.mp j.2).1)
    (mem_sdiff.mp (hf i.1 i.2)).1 (e.symm ▸ (mem_sdiff.mp (hf j.1 j.2)).1)

theorem deletedLower (G : Edges V) (X S : Finset V) :
    nu (inside G X) ≤ nu (inside G (X \ S)) + S.card := by
  obtain ⟨F,f⟩ := maximum (inside G X)
  let J := F.filter fun e => ¬ Disjoint e S
  have ex (e) (i : e ∈ J) : ∃ v, v ∈ e ∧ v ∈ S :=
    not_disjoint_iff.mp (mem_filter.mp i).2
  choose a ha using ex
  have b : J.card ≤ S.card := by
    rw [← card_attach]
    apply card_le_card_of_injOn (fun i => a i.1 i.2)
    · exact fun i _ => (ha i.1 i.2).2
    intro i _ j _ eq
    change a i.1 i.2 = a j.1 j.2 at eq
    apply Subtype.ext
    exact f.uniq (mem_filter.mp i.2).1 (mem_filter.mp j.2).1 (ha _ i.2).1 (eq.symm ▸ (ha _ j.2).1)
  have l := insideIff.mp f.toMatch
  have u : Match (inside G (X \ S)) (F \ J) := by
    refine insideIff.mpr ⟨l.1.part sdiff_subset,?_⟩
    intro x t
    obtain ⟨e,q,r⟩ := memV.mp t
    obtain ⟨p,g⟩ := mem_sdiff.mp q
    exact mem_sdiff.mpr ⟨l.2 (memV.mpr ⟨_,p,r⟩),fun h =>
      g (mem_filter.mpr ⟨p,not_disjoint_iff.mpr ⟨_,r,h⟩⟩)⟩
  have v := u.le
  rw [card_sdiff_of_subset (show J ⊆ F from filter_subset _ _), f.size] at v
  omega

theorem tutteUpper (p : S ⊆ X) :
    (oddBlocks G (X \ S)).card ≤ (X.card - 2*nu (inside G X)) + S.card := by
  obtain ⟨F,f⟩ := maximum (inside G (X \ S))
  have b := oddHole f.toMatch
  rw [card_sdiff_of_subset (insideIff.mp f.toMatch).2,f.count,f.size,card_sdiff_of_subset p] at b
  have := deletedLower G X S
  omega


theorem blocksAtB (G : Edges V) (X : Finset V) :
    blocks G (Dset G X) ⊆ oddBlocks G (X \ Bset G X) := by
  intro U p
  have a := memBlocks.mp p
  exact mem_filter.mpr ⟨memBlocks.mpr ⟨closedTrans (closedD G X) a.1,a.2⟩,
    fcParity (gallaiFC a)⟩

theorem Bsub (G : Edges V) (X : Finset V) : Bset G X ⊆ X :=
  fun _ l => (mem_inter.mp (mem_sdiff.mp l).1).2

theorem gallaiCount (G : Edges V) (X : Finset V) :
    (blocks G (Dset G X)).card = X.card - 2*nu (inside G X) + (Bset G X).card := by
  refine le_antisymm ((card_le_card (blocksAtB G X)).trans (tutteUpper (Bsub _ _))) ?_
  obtain ⟨M,m⟩ := maximum (inside G (X \ Bset G X))
  let H := (X \ Bset G X) \ verts M
  have hd : H ⊆ Dset G X := fun _ t => (stripRows G X).1.subset
    (mem_filter.mpr ⟨(mem_sdiff.mp t).1,M,m,(mem_sdiff.mp t).2⟩)
  have ex (x) (l : x ∈ H) : ∃ U ∈ blocks G (Dset G X), x ∈ U := blockExists G (hd l)
  choose f hf hx using ex
  have bound : H.card ≤ (blocks G (Dset G X)).card := by
    rw [← card_attach]
    apply card_le_card_of_injOn (fun i => f _ i.2)
    · exact fun i _ => hf _ i.2
    intro i _ j _ e
    change f i.1 i.2 = f j.1 j.2 at e
    apply Subtype.ext
    have u := memBlocks.mp (hf _ i.2)
    have s := u.1.1.trans (stripRows G X).1.symm.subset
    have w := blockSingle u.2 s m (hx _ i.2) (mem_sdiff.mp i.2).2
    exact by_contra fun r => (mem_sdiff.mp j.2).2 (w (mem_erase.mpr ⟨Ne.symm r,e.symm ▸ hx _ j.2⟩))
  unfold H at bound
  rw [card_sdiff_of_subset (insideIff.mp m.toMatch).2,m.count,m.size,card_sdiff_of_subset (Bsub G X)] at bound
  have := (stripRows G X).2
  obtain ⟨N,n⟩ := maximum (inside G X)
  have l := card_le_card (insideIff.mp n.toMatch).2
  rw [n.count,n.size] at l
  omega

theorem tutteBerge (G : Edges V) (X : Finset V) :
    (X.powerset.sup fun S => (oddBlocks G (X \ S)).card - S.card) =
      X.card - 2*nu (inside G X) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro S l
    have := tutteUpper (G := G) (mem_powerset.mp l)
    omega
  have v := card_le_card (blocksAtB G X)
  rw [gallaiCount] at v
  exact le_trans (show X.card - 2*nu (inside G X) ≤
    (oddBlocks G (X \ Bset G X)).card - (Bset G X).card by omega)
    (Finset.le_sup (f := fun S => (oddBlocks G (X \ S)).card - S.card)
      (mem_powerset.mpr (Bsub G X)))

def touches (G : Edges V) (L : Edges V) (S : Finset V) :=
  L.filter fun U => ∃ x ∈ S, ∃ y ∈ U, adj G x y

theorem exposedErase (l : z ∈ Dset G X) : nu (inside G (X.erase z)) = nu (inside G X) := by
  obtain ⟨_,M,m,d⟩ := mem_filter.mp l
  obtain ⟨F,f⟩ := maximum (inside G (X.erase z))
  obtain ⟨r,t⟩ := insideIff.mp m.toMatch
  obtain ⟨u,v⟩ := insideIff.mp f.toMatch
  have a : Match (inside G X) F := insideIff.mpr ⟨u,v.trans (erase_subset _ _)⟩
  have b : Match (inside G (X.erase z)) M := insideIff.mpr ⟨r,fun _ l =>
    mem_erase.mpr ⟨fun e => d (e ▸ l),t l⟩⟩
  exact le_antisymm (f.size.symm.trans_le a.le) (m.size.symm.trans_le b.le)

theorem strictSurplus (p : S ⊆ Bset G X) (nz : S.Nonempty) :
    S.card < (touches G (blocks G (Dset G X)) S).card := by
  obtain ⟨x,q⟩ := nz
  obtain ⟨i,_⟩ := mem_sdiff.mp (p q)
  obtain ⟨z,d,nbz⟩ := mem_biUnion.mp (mem_inter.mp i).1
  let J := Bset G X \ S
  let L := blocks G (Dset G X)
  let T := touches G L S
  have zx := (mem_filter.mp d).1
  have j : J ⊆ X.erase z := by
    intro y v
    have a := (mem_sdiff.mp v).1
    exact mem_erase.mpr ⟨fun t => (mem_sdiff.mp a).2 (t.symm ▸ d),Bsub _ _ a⟩
  have sub : L \ T ⊆ oddBlocks G (X.erase z \ J) := by
    intro U r
    obtain ⟨a,b⟩ := mem_sdiff.mp r
    have k := memBlocks.mp a
    have qz : z ∉ U := fun t => b (mem_filter.mpr ⟨a,x,q,z,t,adjSym (memNb.mp nbz)⟩)
    have t := closedTrans (closedD G X) k.1
    refine mem_filter.mpr ⟨memBlocks.mpr ⟨⟨?_,?_⟩,k.2⟩,fcParity (gallaiFC k)⟩
    · intro v e
      obtain ⟨w,f⟩ := mem_sdiff.mp (t.1 e)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun l => qz (l ▸ e),w⟩,fun h => f (mem_sdiff.mp h).1⟩
    intro u l y h m
    have ys : y ∉ S := fun e => b (mem_filter.mpr ⟨a,y,e,u,l,adjSym m⟩)
    obtain ⟨yv,yn⟩ := mem_sdiff.mp h
    exact t.2 _ l _ (mem_sdiff.mpr ⟨(mem_erase.mp yv).2,
      fun e => yn (mem_sdiff.mpr ⟨e,ys⟩)⟩) m
  have u := (card_le_card sub).trans (tutteUpper (G := G) j)
  have l : L.card = _ := gallaiCount G X
  have jt : J.card = _ := card_sdiff_of_subset p
  have b : T ⊆ L := filter_subset _ _
  rw [card_sdiff_of_subset b,card_erase_of_mem zx,exposedErase d] at u
  obtain ⟨M,m⟩ := maximum (inside G (X.erase z))
  have k := card_le_card (insideIff.mp m.toMatch).2
  rw [m.count,m.size,exposedErase d,card_erase_of_mem zx] at k
  have := card_pos.mpr (show X.Nonempty from ⟨_,zx⟩)
  have := card_le_card p
  change S.card < T.card
  omega


def Assignment (G : Edges V) (X : Finset V) (L : Edges V) (f : V → Finset V) :=
  Set.InjOn f X ∧ ∀ x ∈ X, f x ∈ L ∧ ∃ y ∈ f x, adj G x y

theorem rowHall (L : Edges V) (w : ∀ S ⊆ X, S.card ≤ (touches G L S).card) :
    ∃ f, Assignment G X L f := by
  let t : X → Edges V := fun x => L.filter fun U => ∃ y ∈ U, adj G x y
  have a (S : Finset X) : S.card ≤ (S.biUnion t).card := by
    have e : S.image Subtype.val ⊆ X := by
      intro x q
      obtain ⟨z,_,rfl⟩ := mem_image.mp q
      exact z.2
    have g := w _ e
    rw [card_image_of_injective _ Subtype.val_injective] at g
    refine g.trans (card_le_card ?_)
    intro U q
    obtain ⟨u,x,k,r⟩ := mem_filter.mp q
    obtain ⟨z,i,rfl⟩ := mem_image.mp k
    exact mem_biUnion.mpr ⟨_,i,mem_filter.mpr ⟨u,r⟩⟩
  obtain ⟨f,i,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp a
  let g (x : V) := if p : x ∈ X then f ⟨x,p⟩ else ∅
  refine ⟨g,?_,?_⟩
  · intro x p y q r
    change x ∈ X at p
    change y ∈ X at q
    simp only [g,dite_eq_left p,dite_eq_left q] at r
    exact congrArg Subtype.val (i r)
  intro x p
  simp only [g,dite_eq_left p]
  exact mem_filter.mp (h ⟨x,p⟩)

theorem rowAvoid (sub : S ⊆ Bset G X) (U : Finset V) :
    ∃ f, Assignment G S ((blocks G (Dset G X)).erase U) f := by
  apply rowHall
  intro T a
  by_cases z : T = ∅
  · simp [z]
  have b := strictSurplus (a.trans sub) (ne_empty_iff_nonempty.mp z)
  have e : touches G ((blocks G (Dset G X)).erase U) T =
      (touches G (blocks G (Dset G X)) T).erase U := by
    ext K
    simp only [touches,mem_erase,mem_filter]
    tauto
  rw [e]
  by_cases i : U ∈ touches G (blocks G (Dset G X)) T
  · rw [card_erase_of_mem i]
    omega
  rw [erase_eq_of_notMem i]
  omega

theorem rowForce (_p : x ∈ Bset G X) (k : U ∈ blocks G (Dset G X))
    (edge : ∃ y ∈ U, adj G x y) :
    ∃ f, Assignment G (Bset G X) (blocks G (Dset G X)) f ∧ f x = U := by
  obtain ⟨f,i,h⟩ := rowAvoid (erase_subset x (Bset G X)) U
  let g (y : V) := if y = x then U else f y
  have other (y : V) (v : y ∈ Bset G X) (q : y ≠ x) :
      g y ≠ U ∧ g y = f y := by
    simp only [g,ite_eq_right q,and_true]
    exact (mem_erase.mp (h y (mem_erase.mpr ⟨q,v⟩)).1).1
  refine ⟨g,⟨?_,?_⟩,by simp [g]⟩
  · intro a r b s l
    by_cases u : a = x
    · subst a
      by_contra n
      exact (other b s (Ne.symm n)).1 (l.symm.trans (by simp [g]))
    by_cases v : b = x
    · subst b
      exact ((other a r u).1 (l.trans (by simp [g]))).elim
    rw [(other a r u).2,(other b s v).2] at l
    exact i (mem_erase.mpr ⟨u,r⟩) (mem_erase.mpr ⟨v,s⟩) l
  intro a r
  by_cases u : a = x
  · subst a
    simp only [g,ite_eq_left rfl]
    exact ⟨k,edge⟩
  rw [(other a r u).2]
  obtain ⟨a,b⟩ := h a (mem_erase.mpr ⟨u,r⟩)
  exact ⟨(mem_erase.mp a).2,b⟩


def FreeAt (G : Edges V) (x : V) (A : Edges V) :=
  ∃ F, MaxM G F ∧ x ∉ verts F ∧ A ⊆ F

theorem freeMono (q : FreeAt G x A) (p : B ⊆ A) : FreeAt G x B := by
  obtain ⟨F,m,u,s⟩ := q
  exact ⟨F,m,u,p.trans s⟩

theorem freeEx (q : FreeAt G x A) : Ex G x := by
  obtain ⟨F,m,u,_⟩ := q
  exact ⟨F,m,u⟩

theorem matePair (m : Match G M) (i : x ∈ verts M) :
    ∃ y, adj G x y ∧ ({x,y} : Finset V) ∈ M := by
  obtain ⟨e,j,l⟩ := memV.mp i
  obtain ⟨y,t,s⟩ := exists_mem_ne (by rw [m.two _ j]; decide : 1 < e.card) x
  have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,l,t]) (by rw [m.two _ j,card_pair s.symm])
  exact ⟨y,⟨s.symm,eq.symm ▸ m.sub j⟩,eq.symm ▸ j⟩

theorem walkStep (a : adj G x y) (q : FreeAt G x A) (r : y ∉ verts A) :
    ∃ t, adj G y t ∧ FreeAt G t (insert {x,y} A) := by
  obtain ⟨F,m,u,s⟩ := q
  obtain ⟨t,at',i⟩ := matePair m.toMatch (exFree m a u)
  obtain ⟨n,d⟩ := shiftHole m a u i (mem_insert_self _ _)
    (show t ∈ ({y,t} : Finset V) by simp) at'.1.symm
  exact ⟨t,at',_,n,d,insert_subset_insert _ (fun f j => mem_erase.mpr
    ⟨fun eq => r (memV.mpr ⟨_,j,by rw [eq]; simp⟩),s j⟩)⟩

theorem walkBack (a : adj G x y) (b : y ≠ z) (q : FreeAt G x (insert {y,z} A)) :
    FreeAt G z A ∨ ({y,z} : Finset V) ∈ A := by
  obtain ⟨F,m,u,s⟩ := q
  by_cases l : ({y,z} : Finset V) ∈ A
  · exact .inr l
  obtain ⟨n,d⟩ := shiftHole m a u (s (mem_insert_self _ _)) (mem_insert_self _ _)
    (show z ∈ ({y,z} : Finset V) by simp) b.symm
  exact .inl ⟨_,n,d,fun f j => mem_insert_of_mem (mem_erase.mpr
    ⟨fun eq => l (eq ▸ j),s (mem_insert_of_mem j)⟩)⟩

theorem walkSwap (a : adj G x y) (b : y ≠ z) (q : FreeAt G x A)
    (i : ({y,z} : Finset V) ∈ A) : FreeAt G z (A.erase {y,z}) := by
  rw [← insert_erase i] at q
  exact (walkBack a b q).resolve_right (notMem_erase _ _)

theorem reachBoundary (m : Match G M) (ex : Ex G x) (xv : x ∈ verts M) :
    ∃ u v, u ∉ verts M ∧ Ex G u ∧ v ∈ verts M ∧ adj G u v := by
  obtain ⟨F,f,u⟩ := ex
  suffices ∀ k : ℕ, ∀ R ⊆ M, M.card ≤ R.card + k → ∀ v ∈ verts M, FreeAt G v R →
        ∃ a b, a ∉ verts M ∧ Ex G a ∧ b ∈ verts M ∧ adj G a b from
      this M.card ∅ (empty_subset _) (by omega) x xv ⟨F,f,u,empty_subset _⟩
  intro k
  induction k with
    | zero =>
      intro R s c v l w
      obtain ⟨N,_,d,r⟩ := w
      have e := eq_of_subset_of_card_le s (by omega)
      exact (d (vmono r (e.symm ▸ l))).elim
    | succ k ih =>
      intro R s c v l w
      obtain ⟨y,a,i⟩ := matePair m l
      have h : ({v,y} : Finset V) ∉ R := by
        obtain ⟨N,_,d,r⟩ := w
        exact fun j => d (memV.mpr ⟨_,r j,by simp⟩)
      have d : y ∉ verts R := by
        intro j
        obtain ⟨f,o,b⟩ := memV.mp j
        exact h ((m.uniq (s o) i b (by simp)).symm ▸ o)
      obtain ⟨b,ab,r⟩ := walkStep a w d
      by_cases bm : b ∈ verts M
      · exact ih _ (insert_subset i s) (by rw [card_insert_of_notMem h]; omega) b bm r
      exact ⟨b,y,bm,freeEx r,memV.mpr ⟨_,i,by simp⟩,adjSym ab⟩


def Ready (G R : Edges V) :=
  ∀ x, x ∉ verts R → Ex G x → FreeAt G x R

def Distant (G M : Edges V) (T : Finset V) (h : ℕ) :=
  ∀ x ∈ T, Ex G x ∧ ∀ A ⊆ M, FreeAt G x A → A.card ≤ h

theorem pairCharge (T : Finset V) (M : Edges V) (i : ({x,y} : Finset V) ∈ M)
    {a b : ℕ} (p : x ∈ T → 0 < a) (q : y ∈ T → 0 < b) :
    (T ∩ verts M).card ≤ (T ∩ verts (M.erase {x,y})).card + a + b := by
  have r : (T ∩ {x}).card ≤ a := by
    by_cases j : x ∈ T
    · simpa [j] using Nat.succ_le_of_lt (p j)
    simp [j]
  have s : (T ∩ {y}).card ≤ b := by
    by_cases j : y ∈ T
    · simpa [j] using Nat.succ_le_of_lt (q j)
    simp [j]
  have l : T ∩ verts M ⊆ (T ∩ verts (M.erase {x,y})) ∪ (T ∩ {x}) ∪ (T ∩ {y}) := by
    intro z hz
    obtain ⟨m,n⟩ := mem_inter.mp hz
    obtain ⟨e,v,k⟩ := memV.mp n
    by_cases d : e = {x,y}
    · subst e
      simp at k
      rcases k with rfl|rfl <;> simp [m]
    exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
      ⟨m,memV.mpr ⟨e,mem_erase.mpr ⟨d,v⟩,k⟩⟩))
  exact (card_le_card l).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left r _)) s))

theorem earGrowth {P R : Edges V} (m : Match G M) (far : Distant G M T h)
    (cover : P ∪ R ⊆ M) (dis : Disjoint P R) (r : Ready G (P ∪ R))
    (a : adj G x y) (u : FreeAt G x R) (v : FreeAt G y P) :
    ∃ C ⊆ R, FreeAt G y (P ∪ C) ∧
      (∀ t ∈ verts R, t ∉ verts C → FreeAt G t C) ∧
      (T ∩ verts R).card + (h+1-R.card) + (h+1-(P.card+R.card)) ≤
        (T ∩ verts C).card + (h+1-C.card) + (h+1-(P.card+C.card)) := by
  induction R using Finset.strongInductionOn generalizing P x y with
  | _ R ih =>
    have rm := (union_subset_iff.mp cover).2
    by_cases yr : y ∈ verts R
    · obtain ⟨z,b,i⟩ := matePair (m.part rm) yr
      let e : Finset V := {y,z}
      let L := R.erase e
      have ep : e ∉ P := fun k => disjoint_left.mp dis k i
      have sl : L ⊆ R := erase_subset _ _
      have el : e ∉ L := notMem_erase _ _
      have dl : Disjoint (insert e P) L := by
        rw [disjoint_insert_left]
        exact ⟨el,dis.mono_right sl⟩
      have eq : insert e P ∪ L = P ∪ R := by
        rw [insert_union,← union_insert,show insert e L = R from insert_erase i]
      have wz := walkSwap a b.1 u i
      have zv : z ∉ verts P := fun j => disjoint_left.mp
        (m.separate (union_subset_iff.mp cover).1 rm dis) j (memV.mpr ⟨_,i,by simp⟩)
      obtain ⟨w,bw,q⟩ := walkStep b v zv
      obtain ⟨C,cs,back,ex,cnt⟩ := ih L (erase_ssubset i)
        (show insert e P ∪ L ⊆ M by rw [eq]; exact cover) dl (by rw [eq]; exact r) bw wz q
      have ec : e ∉ C := fun j => el (cs j)
      rw [insert_union] at back
      have back' : FreeAt G w (insert {z,y} (P ∪ C)) := by
        rw [pair_comm z y]
        exact back
      have yy := (walkBack (adjSym bw) b.1.symm back').resolve_right
        (by rw [pair_comm z y]; exact fun j => (mem_union.mp j).elim ep ec)
      have pm : P ∪ C ⊆ M := (union_subset_union (Subset.refl _) (cs.trans sl)).trans cover
      have ps : (P ∪ C).card = P.card+C.card := card_union_of_disjoint (dis.mono_right (cs.trans sl))
      refine ⟨C,cs.trans sl,yy,?_,?_⟩
      · intro t tr tc
        obtain ⟨f,j,k⟩ := memV.mp tr
        by_cases fe : f = e
        · subst f
          simp [e] at k
          rcases k with rfl|rfl
          · exact freeMono yy subset_union_right
          exact freeMono wz cs
        exact ex t (memV.mpr ⟨_,mem_erase.mpr ⟨fe,j⟩,k⟩) tc
      have cl : L.card + 1 = R.card := by
        have := card_pos.mpr (show R.Nonempty from ⟨_,i⟩)
        unfold L
        rw [card_erase_of_mem i]
        omega
      rw [card_insert_of_notMem ep] at cnt
      have ch := pairCharge T R i (a := h+1-(P.card+C.card) - (h+1-(P.card+1+C.card)))
        (b := h+1-L.card - (h+1-R.card))
        (fun j => by have := (far y j).2 _ pm yy; omega)
        (fun j => by have hv : L.card ≤ h := (far z j).2 L (sl.trans rm) wz; omega)
      change (T ∩ verts R).card ≤ (T ∩ verts L).card + _ + _ at ch
      omega
    have yp : y ∉ verts P := by
      obtain ⟨F,_,d,s⟩ := v
      exact fun j => d (vmono s j)
    exact ⟨R,Subset.refl _,r y (by simp [joinVerts,yr,yp]) (freeEx v),
      fun _ l j => (j l).elim,le_rfl⟩


theorem farSlots (m : Match G M) (far : Distant G M T h)
    (s : A ⊆ M) (r : Ready G A) : (T ∩ verts A).card ≤ 2 * min A.card (h+1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have am := m.part s
    by_cases lt : A.card ≤ h+1
    · rw [min_eq_left lt,← am.count]
      exact card_le_card inter_subset_right
    rw [min_eq_right (by omega)]
    by_cases ne : (T ∩ verts A).Nonempty
    · obtain ⟨x,j⟩ := ne
      obtain ⟨t,xv⟩ := mem_inter.mp j
      obtain ⟨u,v,uo,ue,va,uv⟩ := reachBoundary am (far x t).1 xv
      have ur := r u uo ue
      by_cases ve : Ex G v
      · have emp : FreeAt G v ∅ := by
          obtain ⟨F,f,o⟩ := ve
          exact ⟨F,f,o,empty_subset _⟩
        obtain ⟨C,cs,vc,ex,cnt⟩ := earGrowth (P := ∅) m far (by simpa using s)
          (by simp) (by simpa using r) uv ur emp
        simp only [empty_union,card_empty,zero_add] at vc cnt
        have vc' : v ∉ verts C := by
          obtain ⟨F,_,o,hf⟩ := vc
          exact fun i => o (vmono hf i)
        have ready : Ready G C := by
          intro y l q
          by_cases j : y ∈ verts A
          · exact ex y j l
          exact freeMono (r y j q) cs
        have := ih C ⟨cs,fun rev => vc' (vmono rev va)⟩ (cs.trans s) ready
        omega
      obtain ⟨w,b,i⟩ := matePair am va
      have wr := walkSwap uv b.1 ur i
      have ready : Ready G (A.erase {v,w}) := by
        intro y l q
        by_cases j : y ∈ verts A
        · obtain ⟨e,k,d⟩ := memV.mp j
          have eq : e = {v,w} := by_contra fun h => l (memV.mpr ⟨_,mem_erase.mpr ⟨h,k⟩,d⟩)
          rw [eq] at d
          simp at d
          rcases d with rfl|rfl
          · exact (ve q).elim
          exact wr
        exact freeMono (r y j q) (erase_subset _ _)
      have er := (erase_subset {v,w} A).trans s
      have recB := ih _ (erase_ssubset i) er ready
      have ch := pairCharge T A i (a := 0) (b := 0)
        (fun j => (ve (far v j).1).elim) (fun j => by
          have := (far w j).2 _ er wr
          rw [card_erase_of_mem i] at this
          omega)
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem exposureBound (m : MaxM G M) (far : Distant G M T h)
    (one : (T \ verts M).card ≤ 1) : T.card ≤ 2*(h+1) := by
  have r : Ready G M := fun _ p _ => ⟨M,m,p,Subset.refl _⟩
  have a := farSlots m.toMatch far (Subset.refl _) r
  have d := card_sdiff_add_card_inter T (verts M)
  by_cases l : M.card ≤ h
  · omega
  have sub : T ⊆ verts M := fun x i => by_contra fun o =>
    l ((far x i).2 _ (Subset.refl _) ⟨M,m,o,Subset.refl _⟩)
  rw [inter_eq_left.mpr sub] at a
  omega

theorem nearMax (mz : PM G (X.erase z) M) (i : z ∈ X) :
    MaxM (inside G X) M := by
  have m := insideIff.mpr ⟨mz.1,mz.2.subset.trans (erase_subset _ _)⟩
  obtain ⟨F,f⟩ := maximum (inside G X)
  have b := card_le_card (insideIff.mp f.toMatch).2
  have c := mz.1.count
  rw [mz.2,card_erase_of_mem i] at c
  rw [f.count,f.size] at b
  exact ⟨m,le_antisymm m.le (by omega)⟩

theorem exposureLemma (mz : PM G (X.erase z) M) (i : z ∈ X) (h : ℕ) :
    (X.filter fun x => HasPM G (X.erase x) ∧
      ∀ F, PM G (X.erase x) F → (F ∩ M).card ≤ h).card ≤ 2*(h+1) := by
  have m := nearMax mz i
  apply exposureBound m
  · intro x j
    obtain ⟨xv,⟨F,f⟩,q⟩ := mem_filter.mp j
    refine ⟨⟨F,nearMax f xv,by simp [f.2]⟩,?_⟩
    rintro A s ⟨L,l,u,t⟩
    obtain ⟨w,r⟩ := insideIff.mp l.toMatch
    have v : verts L = X.erase x := by
      refine eq_of_subset_of_card_le (fun y a => mem_erase.mpr ⟨fun eq => u (eq ▸ a),r a⟩) ?_
      rw [w.count,l.size,← (nearMax f xv).size,← f.1.count,f.2]
    exact (card_le_card (subset_inter t s)).trans (q L ⟨w,v⟩)
  rw [mz.2]
  apply card_le_one.mpr
  intro x p y q
  simp only [mem_sdiff,mem_filter,mem_erase] at p q
  grind

end General
