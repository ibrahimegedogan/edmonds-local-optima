module
public import BipartiteFPT

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopBip
variable {L R : Type} {G : Graph L R} {M F P : Edges L R} {x : L} {y : R} {i k n : ℕ}

structure Chain (G : Graph L R) (M : Edges L R) (k : ℕ) (a : ℕ → L) (b : ℕ → R) : Prop where
  left : a 0 ∉ rows M
  right : b k ∉ cols M
  diag : ∀ i ≤ k, G (a i) (b i)
  link : ∀ i < k, (a (i+1),b i) ∈ M

theorem orderWalk (w : Walk G M x y n P) (h : n = k+1) :
    ∃ (a : ℕ → L) (b : ℕ → R), a 0 = x ∧ b k = y ∧
      (∀ i ≤ k, G (a i) (b i)) ∧ (∀ i < k, (a (i+1),b i) ∈ M) := by
  induction w generalizing k with
  | @last i j g =>
    exact ⟨fun _ => i,fun _ => j,rfl,rfl,fun _ _ => g,fun _ l => by omega⟩
  | @step i j u s d T e p w ih =>
    have pos : 0 < d := by cases w <;> omega
    obtain ⟨a,b,l,r,z,t⟩ := ih (k := k-1) (by omega)
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨(fun n => match n with | 0 => i | m+1 => a m),
        (fun n => match n with | 0 => u | m+1 => b m),rfl,r,?_,?_⟩
      · rintro (_|m) h'
        · exact e
        exact z _ (by omega : m ≤ k+1-1)
      rintro (_|m) h'
      · change (a 0,u) ∈ M
        rwa [l]
      exact t m (by omega)

variable {a : ℕ → L} {b : ℕ → R}

theorem Chain.level (p : Chain G M k a b) (m : Local G M k) (i : ℕ) (l : i ≤ k) :
    lev G M k (a i) = i ∧ colLev G M k (b i) = i := by
  let u := lev G M k
  let v := colLev G M k
  have step (j) (z : j < k) : u (a (j+1)) = v (b j)+1 := rise m.1 (by omega) (p.link j z)
  have down (j) (z : j ≤ k) : v (b j) ≤ u (a j) := downward m (p.diag j z)
  have lo (j) (z : j ≤ k) : u (a j) ≤ j := by
    induction j with
    | zero => exact (freeRow p.left).le
    | succ j ih => rw [step j (by omega)]; have := down j (by omega); omega
  have hi (d) (j) (h : j+d=k) : j ≤ v (b j) := by
    induction d generalizing j with
    | zero =>
      have e : j = k := by omega
      rw [e,show v (b k) = k from freeCol p.right]
    | succ d ih =>
      have := ih (j+1) (by omega)
      have := step j (by omega)
      have := down (j+1) (by omega)
      omega
  change u (a i) = i ∧ v (b i) = i
  have := lo i l
  have := hi (k-i) i (by omega)
  have := down i l
  omega

def Live (a : ℕ → L) (i k : ℕ) (x : L) := ∃ j, i ≤ j ∧ j ≤ k ∧ x = a j

def Leaf (G : Graph L R) (a : ℕ → L) (b : ℕ → R) (i k : ℕ) (x : L) (y : R) :=
  Live a i k x ∧ Live b i k y ∧ G x y ∧ ∀ z, Live b i k z → G x z → z = y

theorem peel (p : Chain G M k a b) (m : Local G M k) (l : i ≤ k) :
    Leaf G a b i k x y ↔ x = a i ∧ y = b i := by
  have no (j u : ℕ) (s : j ≤ k) (t : u ≤ k) (e : G (a j) (b u)) : u ≤ j := by
    have := downward m e
    rwa [(p.level m j s).1,(p.level m u t).2] at this
  constructor
  · rintro ⟨⟨j,w,z,rfl⟩,_,_,q⟩
    have eq := q (b j) ⟨j,w,z,rfl⟩ (p.diag j z)
    have t : j = i := by
      by_contra h
      have s := m.1.edge (p.link (j-1) (by omega))
      rw [show j-1+1=j by omega] at s
      have u := (q _ ⟨j-1,by omega,by omega,rfl⟩ s).trans eq.symm
      have c := (p.level m (j-1) (by omega)).2
      rw [u,(p.level m j z).2] at c
      omega
    subst j
    exact ⟨rfl,eq.symm⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨⟨i,le_rfl,l,rfl⟩,⟨i,le_rfl,l,rfl⟩,p.diag i l,?_⟩
  rintro _ ⟨j,w,z,rfl⟩ e
  rw [le_antisymm (no _ _ l z e) w]

def outside (M : Edges L R) (a : ℕ → L) (k : ℕ) := M.filter fun e => ¬Live a 0 k e.1

theorem reconstruct (p : Chain G M k a b) (m : Local G M k) :
    M = outside M a k ∪ (range k).image (fun i => (a (i+1),b i)) := by
  ext ⟨x,y⟩
  simp only [outside,mem_union,mem_filter,mem_image,mem_range]
  constructor
  · intro e
    by_cases h : Live a 0 k x
    · obtain ⟨(_|i),_,l,rfl⟩ := h
      · exact (p.left (row e)).elim
      exact Or.inr ⟨i,by omega,Prod.ext rfl (m.1.left (p.link i (by omega)) e)⟩
    exact Or.inl ⟨e,h⟩
  rintro (h|⟨i,l,h⟩)
  · exact h.1
  exact h ▸ p.link i l

theorem survives (p : Chain G M k a b) (m : Local G M k) :
    (x ∉ rows (outside M a k) ↔ Live a 0 k x ∨ x ∉ rows M) ∧
    (y ∉ cols (outside M a k) ↔ Live b 0 k y ∨ y ∉ cols M) := by
  constructor
  · simp only [outside,mem_rows,mem_filter]
    grind
  constructor
  · intro z
    by_cases l : y ∈ cols M
    · obtain ⟨x,h⟩ := mem_cols.mp l
      have t : Live a 0 k x := by
        by_contra n
        exact z (col (mem_filter.mpr ⟨h,n⟩))
      obtain ⟨(_|i),_,q,rfl⟩ := t
      · exact (p.left (row h)).elim
      exact Or.inl ⟨i,by omega,by omega,m.1.left h (p.link i (by omega))⟩
    exact Or.inr l
  rintro (⟨i,_,l,rfl⟩|z) t
  · obtain ⟨w,e⟩ := mem_cols.mp t
    obtain ⟨h,n⟩ := mem_filter.mp e
    by_cases y : i = k
    · exact p.right (y ▸ col h)
    exact n ⟨i+1,by omega,by omega,m.1.right h (p.link i (by omega))⟩
  obtain ⟨w,e⟩ := mem_cols.mp t
  exact z (col (mem_filter.mp e).1)

theorem initialTwins (p : Chain G M k a b) (m : Local G M k) (pos : 0 < k) (e : G x y)
    (l : x ∉ rows (outside M a k)) (z : y ∉ cols (outside M a k)) :
    (x ∉ rows M → y = b 0) ∧ (y ∉ cols M → x = a k) := by
  have h := downward m e
  obtain ⟨u,v⟩ := survives (x := x) (y := y) p m
  constructor
  · intro f
    rw [freeRow f] at h
    rcases v.mp z with ⟨j,_,q,rfl⟩|g
    · rw [(p.level m j q).2] at h
      rw [show j = 0 by omega]
    rw [freeCol g] at h
    omega
  intro f
  rw [freeCol f] at h
  rcases u.mp l with ⟨j,_,q,rfl⟩|g
  · rw [(p.level m j q).1] at h
    rw [show j = k by omega]
  rw [freeRow g] at h
  omega

variable [Fintype L] [Fintype R]

theorem singleStar (m : Valid G M) (s : M.card+1 = nu G)
    (fx : x ∉ rows M) (fy : y ∉ cols M) (e : G x y) {u : L} {v : R}
    (a : u ∉ rows M) (b : v ∉ cols M) (g : G u v) : u = x ∨ v = y := by
  by_contra! h
  have z := ((m.add e fx fy).add g (by simpa [rows,h.1] using a)
    (by simpa [cols,h.2] using b)).le
  have w : (x,y) ∉ M := fun i => fx (row i)
  have q : (u,v) ∉ insert (x,y) M := by
    simp [h.1,show (u,v) ∉ M from fun i => a (row i)]
  rw [card_insert_of_notMem q,card_insert_of_notMem w] at z
  omega

omit [Fintype L] [Fintype R] in
theorem fromCost (m : Valid G M) (d : ell G M = ↑(k+1 : ℕ)) :
    Local G M k ∧ ∃ a b, Chain G M k a b := by
  have v : Local G M k := local_iff.mpr ⟨m,by rw [d]; exact_mod_cast Nat.lt_succ_self k⟩
  obtain ⟨x,y,n,P,l,z,t,w,rest⟩ := ell_le.mp d.le
  have h : n = k+1 := by
    by_contra b
    exact v.2 ⟨x,y,n,P,by omega,z,t,⟨w,rest⟩⟩
  obtain ⟨a,b,r,s,u,g⟩ := orderWalk w h
  exact ⟨v,a,b,by rwa [r],by rwa [s],u,g⟩

end TopBip
