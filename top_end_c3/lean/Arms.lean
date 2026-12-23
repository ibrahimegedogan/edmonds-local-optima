module
public import Cone

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {I V : Type} [Fintype I] {t : I → ℕ → V} {h k r s : ℕ} {i j : I} {x y : V} {G M F : Edges V}

def Numbering (t : I → ℕ → V) := ∀ i m j n, t i m = t j n → i = j ∧ m = n

def arm (t : I → ℕ → V) (h : ℕ) (i : I) := (range (2*h+1)).image (t i)
def fan (t : I → ℕ → V) (h : ℕ) := univ.biUnion (arm t h)
def link (i j : I) (r s h : ℕ) :=
  (i = j ∧ (r+1)/2 ≤ (s+1)/2+1 ∧ (s+1)/2 ≤ (r+1)/2+1) ∨
    ((r+1)/2 = h ∧ (s+1)/2 = h)

def arms (t : I → ℕ → V) (h : ℕ) := (clique (fan t h)).filter fun e =>
  ∀ i r j s, t i r ∈ e → t j s ∈ e → link i j r s h

def selected (t : I → ℕ → V) (h : ℕ) (i : I) :=
  (range h).image fun k => ({t i (2*k+1),t i (2*k+2)} : Finset V)

def allSelected (t : I → ℕ → V) (h : ℕ) := univ.biUnion (selected t h)

omit [Fintype I] in
theorem armMem : x ∈ arm t h i ↔ ∃ r ≤ 2*h, t i r = x := by
  simp [arm,Nat.lt_succ_iff]

omit [Fintype I] in
theorem armTag (n : Numbering t) : t j s ∈ arm t h i ↔ i = j ∧ s ≤ 2*h := by
  rw [armMem]
  constructor
  · rintro ⟨r,a,e⟩
    obtain ⟨rfl,rfl⟩ := n _ _ _ _ e
    exact ⟨rfl,a⟩
  rintro ⟨rfl,a⟩
  exact ⟨_,a,rfl⟩

theorem fanMem : x ∈ fan t h ↔ ∃ i, ∃ r ≤ 2*h, t i r = x := by simp [fan,armMem]

theorem fanIn (i : I) (l : r ≤ 2*h) : t i r ∈ fan t h :=
  fanMem.mpr ⟨i,r,l,rfl⟩

omit [Fintype I] in
theorem armCount (n : Numbering t) (h : ℕ) (i : I) : (arm t h i).card = 2*h+1 := by
  rw [arm,card_image_of_injective _ (show Function.Injective (t i) from
    fun _ _ d => (n _ _ _ _ d).2),card_range]

omit [Fintype I] in
theorem armApart (n : Numbering t) (h : ℕ) (d : i ≠ j) : Disjoint (arm t h i) (arm t h j) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨r,_,rfl⟩ := armMem.mp a
  exact d (armTag n |>.mp b).1.symm

theorem fanCount (n : Numbering t) (h : ℕ) : (fan t h).card = Fintype.card I*(2*h+1) := by
  rw [fan,card_biUnion (fun _ _ _ _ d => armApart n _ d)]
  simp [armCount n]

theorem armsSimple (t : I → ℕ → V) (h : ℕ) : Simple (arms t h) :=
  fun _ j => (mem_powersetCard.mp (mem_filter.mp j).1).2

theorem armsSupport (t : I → ℕ → V) (h : ℕ) : verts (arms t h) ⊆ fan t h := by
  intro x l
  obtain ⟨e,j,p⟩ := memV.mp l
  exact (mem_powersetCard.mp (mem_filter.mp j).1).1 p

theorem armEdge (n : Numbering t) (a : r ≤ 2*h) (b : s ≤ 2*h)
    (d : t i r ≠ t j s) (l : link i j r s h) : adj (arms t h) (t i r) (t j s) := by
  refine ⟨d,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_pair d⟩,?_⟩⟩
  · simp [insert_subset_iff,fanIn i a,fanIn j b]
  intro u p v q c e
  simp only [mem_insert,mem_singleton] at c e
  rcases c with c|c <;> rcases e with e|e <;>
    obtain ⟨rfl,rfl⟩ := n _ _ _ _ c <;> obtain ⟨rfl,rfl⟩ := n _ _ _ _ e <;>
    unfold link at * <;> grind

theorem armNext (n : Numbering t) (a : r ≤ 2*h) (b : s ≤ 2*h)
    (d : r ≠ s) (l : r ≤ s+2) (u : s ≤ r+2) (i : I) : adj (arms t h) (t i r) (t i s) :=
  armEdge n a b (fun e => d (n _ _ _ _ e).2) (.inl ⟨rfl,by omega,by omega⟩)

omit [Fintype I] in
theorem armSucc (t : I → ℕ → V) (i : I) (k : ℕ) :
    arm t (k+1) i = insert (t i (2*k+1)) (insert (t i (2*k+2)) (arm t k i)) := by
  rw [arm,show 2*(k+1)+1 = 2*k+1+1+1 by omega,range_add_one,range_add_one,
    image_insert,image_insert,insert_comm]
  rfl

theorem selectedPM (n : Numbering t) (i : I) (l : k ≤ h) :
    PM (arms t h) ((arm t k i).erase (t i 0)) (selected t k i) := by
  induction k with
  | zero => simp [arm,selected,PM,blank,verts]
  | succ k ih =>
    rw [selected,range_add_one,image_insert]
    have p : adj (arms t h) (t i (2*k+1)) (t i (2*k+2)) :=
      armNext n (by omega) (by omega) (by omega) (by omega) (by omega) i
    have d (s : ℕ) (a : 0 < s) : t i s ≠ t i 0 := fun e => by have := (n _ _ _ _ e).2; omega
    apply pmInsert p (mem_erase.mpr ⟨d _ (by omega),(armTag n).mpr ⟨rfl,by omega⟩⟩)
      (mem_erase.mpr ⟨d _ (by omega),(armTag n).mpr ⟨rfl,by omega⟩⟩)
    have eq : ((arm t (k+1) i).erase (t i 0)) \ {t i (2*k+1),t i (2*k+2)} =
        (arm t k i).erase (t i 0) := by
      rw [armSucc]
      have a : t i (2*k+1) ∉ arm t k i := by rw [armTag n]; omega
      have b : t i (2*k+2) ∉ arm t k i := by rw [armTag n]; omega
      ext; simp; grind
    rw [eq]
    exact ih (by omega)

theorem armFC (n : Numbering t) (i : I) (l : k ≤ h) (a : r ≤ 2*k) :
    HasPM (arms t h) ((arm t k i).erase (t i r)) := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst r; exact ⟨_,selectedPM n i l⟩
  | succ k ih =>
    have sub (p) (v : 2*k < p) : t i p ∉ arm t k i := by rw [armTag n]; omega
    have d (p q) (u : p ≠ q) : t i p ≠ t i q := fun e => u (n _ _ _ _ e).2
    have one (p q s) (ad : adj (arms t h) (t i p) (t i q))
        (b : s ≤ 2*k) (pr : p ≠ r) (qr : q ≠ r) (pc : p ≤ 2*(k+1)) (qc : q ≤ 2*(k+1))
        (eq : ((arm t (k+1) i).erase (t i r)) \ {t i p,t i q} = (arm t k i).erase (t i s)) :
        HasPM (arms t h) ((arm t (k+1) i).erase (t i r)) := by
      obtain ⟨F,f⟩ := ih (by omega) b
      exact ⟨_,pmInsert ad (mem_erase.mpr ⟨d _ _ pr,(armTag n).mpr ⟨rfl,pc⟩⟩)
        (mem_erase.mpr ⟨d _ _ qr,(armTag n).mpr ⟨rfl,qc⟩⟩) (eq.symm ▸ f)⟩
    have u := sub (2*k+1) (by omega)
    have v := sub (2*k+2) (by omega)
    by_cases b : r ≤ 2*k
    · apply one (2*k+1) (2*k+2) r (armNext n (by omega) (by omega) (by omega)
        (by omega) (by omega) i) b (by omega) (by omega) (by omega) (by omega)
      rw [armSucc]; ext; simp; grind
    have cut : r = 2*k+1 ∨ r = 2*k+2 := by omega
    rcases cut with rfl|rfl
    · apply one (2*k) (2*k+2) (2*k) (armNext n (by omega) (by omega) (by omega)
        (by omega) (by omega) i) le_rfl (by omega) (by omega) (by omega) (by omega)
      rw [armSucc]; ext; simp; grind
    apply one (2*k) (2*k+1) (2*k) (armNext n (by omega) (by omega) (by omega)
      (by omega) (by omega) i) le_rfl (by omega) (by omega) (by omega) (by omega)
    rw [armSucc]; ext; simp; grind

omit [Fintype I] in
theorem selectedCount (n : Numbering t) (h : ℕ) (i : I) : (selected t h i).card = h := by
  unfold selected
  rw [card_image_of_injective,card_range]
  intro r s e
  dsimp only at e
  have a : t i (2*r+1) ∈ ({t i (2*s+1),t i (2*s+2)} : Finset V) := by rw [← e]; simp
  rcases mem_insert.mp a with p|p
  · have := (n _ _ _ _ p).2; omega
  have := (n _ _ _ _ (mem_singleton.mp p)).2; omega

theorem chosenMatch (n : Numbering t) (h : ℕ) :
    Match (arms t h) (allSelected t h) ∧ (allSelected t h).card = Fintype.card I*h := by
  have m := mergePieces univ _ _ (fun i => selectedPM n i (le_refl h)) fun i j d =>
    (armApart n h d).mono (erase_subset _ _) (erase_subset _ _)
  refine ⟨m.1,?_⟩
  have dis : ∀ i j, i ≠ j → Disjoint (selected t h i) (selected t h j) := by
    intro i j d
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨x,k⟩ := card_pos.mp (by rw [(selectedPM n i (le_refl h)).1.two _ a]; decide : 0 < e.card)
    have u (s) (l : e ∈ selected t h s) : x ∈ arm t h s :=
      erase_subset _ _ ((selectedPM n s (le_refl h)).2.subset (memV.mpr ⟨_,l,k⟩))
    exact disjoint_left.mp (armApart n h d) (u i a) (u j b)
  rw [allSelected,card_biUnion (fun _ _ _ _ d => dis _ _ d)]
  simp [selectedCount n]


theorem freeArm (n : Numbering t) (m : PM (arms t h) ((fan t h).erase x) F)
    (free : x ∉ arm t h i) : Disjoint F (selected t h i) := by
  apply disjoint_left.mpr
  intro e f g
  obtain ⟨k,l,rfl⟩ := mem_image.mp g
  have lt := mem_range.mp l
  have sub : arm t k i ⊆ (fan t h).erase x := by
    intro u p
    obtain ⟨s,b,rfl⟩ := armMem.mp p
    exact mem_erase.mpr ⟨fun eq => free (eq ▸ (armTag n).mpr ⟨rfl,by omega⟩),fanIn _ (by omega)⟩
  have odd := oddBoundary m sub (by rw [armCount n]; omega)
  obtain ⟨a,q⟩ := card_pos.mp (show 0 < (boundary F (arm t k i)).card by omega)
  obtain ⟨u,p,v,b,edge,_⟩ := crossPairIn m.1.two q
  obtain ⟨r,br,rfl⟩ := armMem.mp p
  have vv := m.2.subset (memV.mpr ⟨_,edge.2,show v ∈ ({t i r,v} : Finset V) by simp⟩)
  obtain ⟨j,s,_,rfl⟩ := fanMem.mp (mem_erase.mp vv).2
  have lk := (mem_filter.mp (m.1.sub edge.2)).2 i r j s (by simp) (by simp)
  rw [armTag n] at b
  unfold link at lk
  have ij : i = j := by grind
  subst j
  simp only [true_and] at b
  have ss : s = 2*k+1 ∨ s = 2*k+2 := by omega
  have mem : t i s ∈ ({t i (2*k+1),t i (2*k+2)} : Finset V) := by
    rcases ss with rfl|rfl <;> simp
  have eq := m.1.uniq edge.2 f (by simp) mem
  have a : t i r ∈ ({t i (2*k+1),t i (2*k+2)} : Finset V) := by rw [← eq]; simp
  rcases mem_insert.mp a with u|u
  · have := (n _ _ _ _ u).2; omega
  have := (n _ _ _ _ (mem_singleton.mp u)).2; omega

theorem fanBound (n : Numbering t) (h : ℕ) :
    NearScore (arms t h) (fan t h) (allSelected t h) h := by
  intro x p F m
  obtain ⟨i,r,a,rfl⟩ := fanMem.mp p
  refine le_trans ?_ (selectedCount n h i).le
  apply card_le_card
  intro e u
  obtain ⟨f,g⟩ := mem_inter.mp u
  obtain ⟨j,_,v⟩ := mem_biUnion.mp g
  by_cases d : j = i
  · exact d ▸ v
  exact (disjoint_left.mp (freeArm n m (i := j) (by simp [armTag n,d])) f v).elim

theorem fanExtend (n : Numbering t) (o : Fintype.card I % 2 = 1) (a : r ≤ 2*h)
    (m : PM (arms t h) ((arm t h i).erase (t i r)) M) :
    ∃ F, PM (arms t h) ((fan t h).erase (t i r)) F ∧ M ⊆ F := by
  let tip (j : I) := t j (2*h)
  let R := (univ : Finset I).erase i
  let T := R.image tip
  have odd : T.card % 2 = 0 := by
    have inj : Function.Injective tip := fun _ _ e => (n _ _ _ _ e).1
    rw [show T = R.image tip from rfl,card_image_of_injective _ inj,
      show R = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ]
    omega
  have cl : clique T ⊆ arms t h := by
    intro e p
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp p
    have endpt (j s) (u : t j s ∈ e) : s = 2*h := by
      obtain ⟨k,_,d⟩ := mem_image.mp (sub u)
      exact (n _ _ _ _ d).2.symm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,sz⟩,fun j s k q u v =>
      .inr ⟨by rw [endpt _ _ u]; omega,by rw [endpt _ _ v]; omega⟩⟩
    intro x u
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub u)
    exact fanIn j le_rfl
  obtain ⟨P,pm⟩ := evenPairs (Subset.refl T) odd
  choose N hn using fun j => armFC n j (le_refl h) (le_refl (2*h))
  let U (j : I) := (arm t h j).erase (tip j)
  have q := mergePieces R U N hn (fun j k d => (armApart n h d).mono
    (erase_subset _ _) (erase_subset _ _))
  have dt : Disjoint (R.biUnion U) T := by
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨j,_,b⟩ := mem_biUnion.mp u
    obtain ⟨k,_,rfl⟩ := mem_image.mp v
    obtain ⟨d,e⟩ := mem_erase.mp b
    exact d (congrArg tip ((armTag n).mp e).1.symm)
  have pm' := joinPM q (show PM (arms t h) T P from ⟨pm.1.mono cl,pm.2⟩) dt
  have eq : R.biUnion U ∪ T = R.biUnion (arm t h) := by
    ext x
    simp only [T,U,mem_union,mem_image,mem_biUnion,mem_erase]
    have e (j) : tip j ∈ arm t h j := (armTag n).mpr ⟨rfl,le_rfl⟩
    grind
  rw [eq] at pm'
  have dis : Disjoint (arm t h i) (R.biUnion (arm t h)) := by
    apply disjoint_left.mpr
    intro x b u
    obtain ⟨j,l,w⟩ := mem_biUnion.mp u
    exact disjoint_left.mp (armApart n h (mem_erase.mp l).1) w b
  have all := joinPM m pm' (dis.mono_left (erase_subset _ _))
  have total : arm t h i ∪ R.biUnion (arm t h) = fan t h := by
    unfold fan
    conv => rhs; rw [← insert_erase (mem_univ i),biUnion_insert]
  have no : t i r ∉ R.biUnion (arm t h) :=
    disjoint_left.mp dis ((armTag n).mpr ⟨rfl,a⟩)
  refine ⟨_,⟨all.1,all.2.trans ?_⟩,subset_union_left⟩
  rw [← total]; ext; simp; grind

theorem fanFC (n : Numbering t) (o : Fintype.card I % 2 = 1) (h : ℕ) :
    FC (arms t h) (fan t h) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  refine ⟨⟨t i 0,fanIn _ (Nat.zero_le _)⟩,?_⟩
  intro x p
  obtain ⟨j,r,a,rfl⟩ := fanMem.mp p
  obtain ⟨M,m⟩ := armFC n j (le_refl h) a
  obtain ⟨F,f,_⟩ := fanExtend n o a m
  exact ⟨F,f⟩


theorem fanAttain (n : Numbering t) (o : Fintype.card I % 2 = 1) (h : ℕ) :
    ∃ x ∈ fan t h, ∃ F, PM (arms t h) ((fan t h).erase x) F ∧
      (F ∩ allSelected t h).card = h := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨F,f,u⟩ := fanExtend n o (Nat.zero_le _) (selectedPM n i (le_refl h))
  have v : t i 0 ∈ fan t h := fanIn _ (Nat.zero_le _)
  refine ⟨_,v,F,f,le_antisymm (fanBound n h _ v _ f) ?_⟩
  exact (selectedCount n h i).symm.le.trans (card_le_card (subset_inter u
    (fun _ j => mem_biUnion.mpr ⟨i,mem_univ _,j⟩)))

def FanLabel (p : ℕ) := Fin p × ℕ

def armLabel (p : ℕ) : Fin p → ℕ → FanLabel p := Prod.mk

theorem coneSharp {p : ℕ} (o : p % 2 = 1) (h : ℕ) :
    ∃ (G M : Edges (FanLabel p)) (X : Finset _), Simple G ∧ verts G ⊆ X ∧ FC G X ∧
      Match G M ∧ (X \ verts M).card = p ∧ M.card = p*h ∧ X.card = p*(2*h+1) ∧
      NearScore G X M h ∧ ∃ x ∈ X, ∃ F, PM G (X.erase x) F ∧ (F ∩ M).card = h := by
  have n : Numbering (armLabel p) := fun _ _ _ _ e => Prod.mk.inj e
  have op : Fintype.card (Fin p) % 2 = 1 := by simpa using o
  obtain ⟨m,b⟩ := chosenMatch n h
  have a := fanCount n h
  rw [Fintype.card_fin] at a b
  refine ⟨_,_,_,armsSimple _ _,armsSupport _ _,fanFC n op h,m,?_,b,a,
    fanBound n h,fanAttain n op h⟩
  rw [card_sdiff_of_subset ((vmono m.sub).trans (armsSupport _ _)),m.count,b,a,
    Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  omega

variable {X : Finset V}

theorem fcConnected (p : FC G X) : Connected G X := by
  refine ⟨p.1,?_⟩
  rintro T c ⟨x,i⟩
  apply Subset.antisymm c.1
  intro y j
  by_contra b
  obtain ⟨_,f⟩ := p.2 y j
  obtain ⟨_,g⟩ := p.2 x (c.1 i)
  have a := pmEven (pmClosed f (U := T)
    ⟨fun _ l => mem_erase.mpr ⟨by grind,c.1 l⟩,
      fun _ l _ k => c.2 _ l _ (mem_erase.mp k).2⟩)
  have d := pmEven (pmClosed g (U := T.erase x)
    ⟨erase_subset_erase _ c.1,fun _ l _ k e =>
      mem_erase.mpr ⟨(mem_erase.mp k).1,c.2 _ (mem_erase.mp l).2 _ (mem_erase.mp k).2 e⟩⟩)
  rw [card_erase_of_mem i] at d
  have := card_pos.mpr (show T.Nonempty from ⟨_,i⟩)
  omega

theorem fcRegion (fc : FC G X) : X ∈ blocks G (Dset G X) := by
  have eq : Dset G X = X := by
    apply filter_true_of_mem
    intro x j
    obtain ⟨F,f⟩ := fc.2 x j
    exact ⟨F,nearMax f j,by simp [f.2]⟩
  rw [eq,memBlocks]
  exact ⟨⟨Subset.refl _,fun _ _ _ j _ => j⟩,fcConnected fc⟩

theorem threeArms (h : ℕ) :
    ∃ (G M : Edges (FanLabel 3)) (X : Finset _), Simple G ∧ verts G ⊆ X ∧ FC G X ∧
      X ∈ blocks G (Dset G X) ∧ X.card = 6*h+3 ∧ X.card-2*nu G = 1 ∧
      Witness G M h ∧ best G (nu G) M = h ∧ beta G (nu G-(h+1)) < nu G := by
  obtain ⟨G,M,X,s,v,fc,m,_,b,a,l,x,i,F,f,d⟩ := coneSharp (p := 3) (by decide) h
  have eq : X.card = 2*F.card+1 := by rw [← card_erase_add_one i,← f.2,f.1.count]
  obtain ⟨N,u⟩ := maximum G
  have sz := card_le_card ((vmono u.sub).trans v)
  rw [u.count,u.size] at sz
  have le := f.1.le
  have count : F.card = nu G := by omega
  have bestEq : best G (nu G) M = h := by
    refine le_antisymm (bestLe ?_) (d.symm.le.trans (bestGe f.1 count M))
    intro A r t
    have sub := (vmono r.sub).trans v
    have one : (X \ verts A).card = 1 := by rw [card_sdiff_of_subset sub,r.count]; omega
    obtain ⟨y,e⟩ := card_eq_one.mp one
    have yv := (mem_sdiff.mp (show y ∈ X \ verts A by simp [e])).1
    have q := matchHoles v r
    rw [e,insideDel] at q
    exact l y yv _ q
  have w : Witness G M h := ⟨m,by omega,bestEq.le⟩
  refine ⟨G,M,X,s,v,fc,fcRegion fc,by omega,by omega,w,bestEq,?_⟩
  exact (dropIff (by omega : 1 ≤ h+1) (by omega)).mpr ⟨M,by simpa using w⟩

theorem fifteenSharp :
    ∃ (G M : Edges (FanLabel 3)) (X : Finset _), Simple G ∧ verts G ⊆ X ∧ FC G X ∧
      X ∈ blocks G (Dset G X) ∧ X.card = 15 ∧ X.card-2*nu G = 1 ∧
      Witness G M 2 ∧ best G (nu G) M = 2 ∧ beta G (nu G-3) < nu G := threeArms 2

end C3
