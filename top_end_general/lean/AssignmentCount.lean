module
public import Barriers

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {I : Type} [Fintype I] {E W : I → I → Prop} {o i j k l : I}

def columns (E : I → I → Prop) (T : Finset I) :=
  univ.filter fun y => ∃ x ∈ T, E x y

def surplus (E : I → I → Prop) :=
  ∀ T, T.Nonempty → T ≠ univ → T.card < (columns E T).card

def marksRare (E W : I → I → Prop) :=
  ∀ f : I → I, Function.Injective f → (∀ x, E x (f x)) →
    ∀ i k, W i (f i) → W k (f k) → i = k

theorem colMem {R : Finset I} : j ∈ columns E R ↔ ∃ i ∈ R, E i j := by simp [columns]

theorem twoForced (a : E i j) (b : E k l) (d : i ≠ k) (r : j ≠ l)
    (hall : ∀ S : Finset I, i ∉ S → k ∉ S →
      S.card ≤ (columns E S \ {j,l}).card) :
    ∃ f : I → I, Function.Injective f ∧ (∀ x, E x (f x)) ∧ f i = j ∧ f k = l := by
  let P := (univ : Finset I) \ {i,k}
  let t (x : P) := (univ.filter (E x.val)) \ {j,l}
  have q (S : Finset P) : S.card ≤ (S.biUnion t).card := by
    have sub : S.image Subtype.val ⊆ P := by
      intro x h
      obtain ⟨w,_,rfl⟩ := mem_image.mp h
      exact w.2
    have u := hall _ (fun h => (mem_sdiff.mp (sub h)).2 (by simp))
      (fun h => (mem_sdiff.mp (sub h)).2 (by simp))
    rw [card_image_of_injective _ Subtype.val_injective] at u
    refine u.trans (card_le_card ?_)
    intro y z
    obtain ⟨c,v⟩ := mem_sdiff.mp z
    obtain ⟨x,p,g⟩ := colMem.mp c
    obtain ⟨w,h,rfl⟩ := mem_image.mp p
    exact mem_biUnion.mpr ⟨_,h,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,g⟩,v⟩⟩
  obtain ⟨u,inj,w⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp q
  let f (x) := if h : x ∈ P then u ⟨x,h⟩ else if x = i then j else l
  have fi : f i = j := by simp [f,P]
  have fk : f k = l := by simp [f,P,d.symm]
  have ff (x) (h : x ∈ P) : f x = u ⟨x,h⟩ := dite_eq_left h
  have ext (x) (h : x ∉ P) : x = i ∨ x = k := by simp [P] at h; tauto
  have avoid (x) (h : x ∈ P) : f x ≠ j ∧ f x ≠ l := by
    rw [ff x h]
    simpa using (mem_sdiff.mp (w ⟨x,h⟩)).2
  refine ⟨f,?_,?_,fi,fk⟩
  · intro x y eq
    by_cases p : x ∈ P
    · by_cases v : y ∈ P
      · rw [ff x p,ff y v] at eq
        exact congrArg Subtype.val (inj eq)
      rcases ext y v with rfl|rfl <;> grind
    by_cases v : y ∈ P
    · rcases ext x p with rfl|rfl <;> grind
    rcases ext x p with rfl|rfl <;> rcases ext y v with rfl|rfl <;> grind
  intro x
  by_cases p : x ∈ P
  · rw [ff x p]
    exact (mem_filter.mp (mem_sdiff.mp (w ⟨x,p⟩)).1).2
  rcases ext x p with rfl|rfl <;> grind

theorem obstruction (diag : ∀ x, E x x) (s : surplus E) (sub : ∀ x y, W x y → E x y)
    (rare : marksRare E W) (a : W i j) (b : W k l) (d : i ≠ k) (r : j ≠ l) :
    ∃ T : Finset I, ∃ v, i ∉ T ∧ k ∉ T ∧ j ∈ insert v T ∧ l ∈ insert v T ∧
      ∀ x ∈ T, ∀ y, E x y → y ∈ insert v T := by
  have h : ¬∀ T : Finset I, i ∉ T → k ∉ T →
      T.card ≤ (columns E T \ {j,l}).card := by
    intro q
    obtain ⟨f,inj,g,p,u⟩ := twoForced (sub _ _ a) (sub _ _ b) d r q
    exact d (rare f inj g i k (by rw [p]; exact a) (by rw [u]; exact b))
  push Not at h
  obtain ⟨T,u,v,h⟩ := h
  have ne := card_pos.mp (Nat.zero_le _ |>.trans_lt h)
  have c := s T ne (fun eq => u (by rw [eq]; simp))
  have q : T ⊆ columns E T := fun x p => colMem.mpr ⟨x,p,diag x⟩
  have z := card_sdiff_add_card_inter (columns E T) {j,l}
  have w := card_le_card (inter_subset_right :
    columns E T ∩ {j,l} ⊆ ({j,l} : Finset I))
  rw [card_pair r] at w
  have eq := eq_of_subset_of_card_le (inter_subset_right :
    columns E T ∩ {j,l} ⊆ ({j,l} : Finset I)) (by rw [card_pair r]; omega)
  have size : (columns E T \ T).card = 1 := by rw [card_sdiff_of_subset q]; omega
  obtain ⟨x,t⟩ := card_eq_one.mp size
  have id : columns E T = insert x T := by rw [← singleton_union,← t,sdiff_union_of_subset q]
  have y : ({j,l} : Finset I) ⊆ columns E T := eq ▸ inter_subset_left
  refine ⟨T,x,u,v,id ▸ y (mem_insert_self _ _),id ▸ y (by simp),?_⟩
  intro z p g f
  rw [← id]
  exact colMem.mpr ⟨_,p,f⟩


def Safe (E : I → I → Prop) (o : I) (U : Finset I) :=
  o ∉ U ∧ ∀ x ∈ U, ∀ y, E x y → y ∈ insert o U

def cone (E : I → I → Prop) (o j : I) :=
  univ.filter fun y => ∀ U, Safe E o U → j ∈ insert o U → y ∈ U

theorem coneMem {x : I} :
    x ∈ cone E o j ↔ ∀ U, Safe E o U → j ∈ insert o U → x ∈ U := by simp [cone]

theorem safeCone (E : I → I → Prop) (o j : I) : Safe E o (cone E o j) := by
  constructor
  · intro h
    have k : Safe E o (univ.erase o) :=
      ⟨notMem_erase _ _,fun _ _ y _ => by simp⟩
    exact k.1 (coneMem.mp h _ k (by simp))
  intro x i y a
  by_cases d : y = o
  · exact mem_insert.mpr (.inl d)
  exact mem_insert_of_mem (coneMem.mpr fun U s v =>
    (mem_insert.mp (s.2 x (coneMem.mp i U s v) y a)).resolve_left d)

theorem coneStart (E : I → I → Prop) (o j : I) : j ∈ insert o (cone E o j) := by
  by_cases d : j = o
  · exact mem_insert.mpr (.inl d)
  exact mem_insert_of_mem (coneMem.mpr fun _ _ v => (mem_insert.mp v).resolve_left d)

theorem noClosed (s : surplus E) {U : Finset I} (a : j ∈ U) (b : i ∉ U)
    (cl : ∀ x ∈ U, ∀ y, E x y → y ∈ U) : False := by
  apply (s U ⟨_,a⟩ (fun eq => b (by rw [eq]; simp))).not_ge
  apply card_le_card
  intro y t
  obtain ⟨x,p,r⟩ := colMem.mp t
  exact cl x p y r

theorem noReturn (diag : ∀ x, E x x) (s : surplus E) (sub : ∀ x y, W x y → E x y)
    (rare : marksRare E W) (root : W o o) (a : W i j) : i ∉ cone E o j := by
  by_cases d : i = o
  · rw [d]; exact (safeCone _ _ _).1
  by_cases r : j = o
  · exact fun h => notMem_empty _ (coneMem.mp h ∅ (by simp [Safe]) (by simp [r]))
  obtain ⟨T,v,t,u,jt,ot,cl⟩ := obstruction diag s sub rare a root d r
  have h := (mem_insert.mp ot).resolve_right u
  subst v
  exact fun q => t (coneMem.mp q _ ⟨u,cl⟩ jt)

theorem markedSeparation (diag : ∀ x, E x x) (s : surplus E) (sub : ∀ x y, W x y → E x y)
    (rare : marksRare E W) (root : W o o) (a : W i j) (b : W k l) : k ∉ cone E o j := by
  have e := noReturn diag s sub rare root a
  have f := noReturn diag s sub rare root b
  intro p
  have d : i ≠ k := fun eq => e (eq.symm ▸ p)
  have r : j ≠ l := fun eq => f (eq ▸ p)
  obtain ⟨T,v,t,u,jt,lt,cl⟩ := obstruction diag s sub rare a b d r
  have cs := safeCone E o j
  have fs := safeCone E o l
  have vp : v ∈ cone E o j := by
    by_contra h
    have z : Safe E o (T ∩ cone E o j) := by
      refine ⟨fun i => cs.1 (mem_inter.mp i).2,?_⟩
      intro x m y xy
      have u1 := cl x (mem_inter.mp m).1 y xy
      have u2 := cs.2 x (mem_inter.mp m).2 y xy
      simp only [mem_insert,mem_inter] at u1 u2 ⊢
      grind
    have jv := coneStart E o j
    have start : j ∈ insert o (T ∩ cone E o j) := by
      simp only [mem_insert,mem_inter] at jt jv ⊢
      grind
    exact u (mem_inter.mp (coneMem.mp p _ z start)).1
  have vo : v ≠ o := fun eq => cs.1 (eq ▸ vp)
  have ot : o ∉ T := by
    intro m
    apply noClosed s (mem_union_left (cone E o j) m) (show i ∉ T ∪ cone E o j by simp [t,e])
    intro x hx y xy
    rcases mem_union.mp hx with h|h
    · have := cl x h y xy
      simp only [mem_insert,mem_union] at this ⊢
      grind
    have := cs.2 x h y xy
    simp only [mem_insert,mem_union] at this ⊢
    grind
  have vn : v ∉ cone E o l := by
    intro h
    have z : Safe E o (T ∪ cone E o l) := by
      refine ⟨by simp [ot,fs.1],?_⟩
      intro x hx y xy
      rcases mem_union.mp hx with q|q
      · have := cl x q y xy
        simp only [mem_insert,mem_union] at this ⊢
        grind
      have := fs.2 x q y xy
      simp only [mem_insert,mem_union] at this ⊢
      grind
    have start : j ∈ insert o (T ∪ cone E o l) := by
      simp only [mem_insert,mem_union] at jt ⊢; grind
    exact (mem_union.mp (coneMem.mp p _ z start)).elim u f
  have l0 := coneStart E o l
  have insideT : l ∈ T ∩ cone E o l := by
    simp only [mem_insert,mem_inter] at l0 lt ⊢; grind
  apply noClosed s insideT (show k ∉ T ∩ cone E o l by simp [u])
  intro x hx y xy
  have u1 := cl x (mem_inter.mp hx).1 y xy
  have u2 := fs.2 x (mem_inter.mp hx).2 y xy
  simp only [mem_insert,mem_inter] at u1 u2 ⊢
  grind


def High (E W : I → I → Prop) (R C : Finset I) :=
  R.card+C.card = Fintype.card I+1 ∧
  (∀ x y, W x y → x ∈ R ∧ y ∈ C) ∧ (∀ x y, E x y → x ∈ R ∨ y ∈ C)

theorem assignmentCount (diag : ∀ x, E x x) (s : surplus E) (sub : ∀ x y, W x y → E x y)
    (rare : marksRare E W) (root : W o o) :
    ∃ R C, High E W R C := by
  let L := univ.filter fun k => ∃ i j, W i j ∧ k ∈ cone E o j
  have mem (k) : k ∈ L ↔ ∃ i j, W i j ∧ k ∈ cone E o j := by simp [L]
  have q : o ∉ L := by
    intro l
    obtain ⟨_,_,_,u⟩ := (mem _).mp l
    exact (safeCone _ _ _).1 u
  refine ⟨univ \ L,insert o L,?_,?_,?_⟩
  · have h := card_le_univ L
    rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem q,card_univ]
    omega
  · intro x y a
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro l
      obtain ⟨_,_,b,u⟩ := (mem _).mp l
      exact markedSeparation diag s sub rare root b a u
    rcases mem_insert.mp (coneStart E o y) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((mem y).mpr ⟨_,_,a,h⟩)
  intro x y b
  by_cases h : x ∈ L
  · obtain ⟨i,j,a,p⟩ := (mem x).mp h
    rcases mem_insert.mp ((safeCone E o j).2 _ p _ b) with l|l
    · exact .inr (mem_insert.mpr (.inl l))
    exact .inr (mem_insert_of_mem ((mem y).mpr ⟨_,_,a,l⟩))
  exact .inl (mem_sdiff.mpr ⟨mem_univ _,h⟩)

theorem noMarks (E : I → I → Prop) (o : I) : ∃ R C, High E (fun _ _ => False) R C :=
  ⟨univ,{o},by simp [High]⟩

theorem portParity {a e f : ℕ} (p : I → ℕ) (width : Fintype.card I = a)
    (odd : ∀ i, p i % 2 = 1) (sum : (∑ i, p i) + 2*(e+f) = a + 2) :
    e + f ≤ 1 ∧ (∀ i, p i = 1 ∨ p i = 3) ∧
    (∀ i j, p i = 3 → p j = 3 → i = j) := by
  have ge (i) : 1 ≤ p i := by have := odd i; omega
  let r (i) := p i - 1
  have eq : ∑ i, p i = (∑ i, r i) + a := by
    calc
      _ = ∑ i, (r i + 1) := sum_congr rfl fun i _ => (Nat.sub_add_cancel (ge i)).symm
      _ = _ := by simp [sum_add_distrib,width]
  have bound (i) : r i ≤ ∑ j, r j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨by omega,?_,?_⟩
  · intro i
    have h := bound i
    unfold r at h eq
    have := odd i
    omega
  intro i j t u
  by_contra d
  have b := sum_le_sum_of_subset (subset_univ ({i,j} : Finset I)) (f := r)
  rw [sum_insert (by simp [d]),sum_singleton] at b
  have ri : r i = 2 := by simp [r,t]
  have rj : r j = 2 := by simp [r,u]
  omega

theorem fiveRows {R C : Finset I} (h : High E W R C)
    (row : Fintype.card I ≤ R.card + 2) (col : Fintype.card I ≤ C.card + 2) :
    Fintype.card I ≤ 5 := by have := h.1; omega

theorem deficientRows {R C : Finset I} {b d : ℕ} (h : High E W R C)
    (cnt : Fintype.card I = b+d) (row : b ≤ R.card + 2) (col : b ≤ C.card + 2) :
    b ≤ d+5 := by have := h.1; omega

end General
