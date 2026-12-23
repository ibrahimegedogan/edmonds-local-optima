module
public import GuardClass

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Guard
namespace Formula
variable {f : Formula} {t : ℕ} {M : f.E t} {src : f.L t} {dst : f.R t} {c : f.Choice}

theorem firstReach (h : Near f t M src .y) (s : Source src) (k : Keep c M src)
    (ht : t ≤ 1) {u : f.L t} (r : Reach (f.graph t) M t u) :
    u = .x ∨ ∃ i, u = .tip i := by
  rcases s with ⟨rfl,rfl⟩|⟨i,rfl⟩
  · exact Or.inl ((h.left _).mp (reach_zero.mp r))
  have one : t = 1 := by have := i.isLt; omega
  subst t
  rcases reach_succ.mp r with l|⟨v,w,r,g,p⟩
  · exact Or.inr ⟨i,(h.left _).mp l⟩
  rw [(h.left _).mp (reach_zero.mp r)] at g
  cases w <;> simp [graph] at g
  subst_vars
  exact Or.inl (h.valid.right p (k.locked (.tail _)))

theorem early (h : Near f t M src .y) (s : Source src) (k : Keep c M src)
    (ht : t ≤ 1) {u : f.L t} (r : Reach (f.graph t) M (t+1) u) :
    u = .x ∨ (∃ i, u = .tip i) ∨ u = .g ∨ ∃ i, u = .main (.truth (i,c.val i)) := by
  rcases reach_succ.mp r with l|⟨v,w,r,g,p⟩
  · rw [(h.left _).mp l]
    rcases s with ⟨_,e⟩|a
    · exact Or.inl e
    exact Or.inr (Or.inl a)
  rcases firstReach h s k ht r with rfl|⟨i,rfl⟩
  · cases w <;> simp [graph] at g
    · exact Or.inr (Or.inr (Or.inl (h.valid.right p (k.locked .gq))))
    · exact Or.inr (Or.inr (Or.inr ⟨_,h.valid.right p (k.locked (.truth _))⟩))
    · exact Or.inl (h.valid.right p (k.locked (.tail _)))
  cases w <;> simp [graph] at g
  exact Or.inl (h.valid.right p (k.locked (.tail _)))

def Choice.Good (c : f.Choice) := ∀ j, c.val (f.var (c.pick j)) ≠ f.bad (c.pick j)

theorem slow (h : Near f t M src .y) (s : Source src) (k : Keep c M src) (ht : t ≤ 1) :
    Local (f.graph t) M (t+2) ∧ (c.Good → Local (f.graph t) M (t+3)) := by
  constructor
  · refine ⟨h.valid,?_⟩
    rw [short_iff h.valid]
    rintro ⟨u,w,r,e,l⟩
    rw [(h.right _).mp l] at e
    rcases early h s k ht r with rfl|⟨_,rfl⟩|rfl|⟨_,rfl⟩ <;> exact e
  intro good
  refine ⟨h.valid,?_⟩
  rw [short_iff h.valid]
  rintro ⟨u,w,r,e,l⟩
  rw [(h.right _).mp l] at e
  rcases reach_succ.mp r with a|⟨v,b,r,g,p⟩
  · rw [(h.left _).mp a] at e
    rcases s with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact e
  have z := early h s k ht r
  cases u <;> simp [graph] at e
  · rw [h.valid.left p (k.locked .ph)] at g
    rcases z with rfl|⟨_,rfl⟩|rfl|⟨_,rfl⟩ <;> exact g
  rename_i i
  cases i <;> simp at e
  rename_i j
  rw [h.valid.left p (k.locked (.literal j))] at g
  rcases z with rfl|⟨_,rfl⟩|rfl|⟨i,rfl⟩
  · exact g
  · exact g
  · exact g
  change f.var (c.pick j) = i ∧ f.bad (c.pick j) = c.val i at g
  exact good j (by rw [g.1,g.2])

theorem choices (f : Formula) : ∃ c : f.Choice, f.Sat → c.Good := by
  by_cases b : f.Sat
  · obtain ⟨σ,p⟩ := b
    exact ⟨⟨σ,fun j => (p j).choose,fun j => (p j).choose_spec.1⟩,
      fun _ j => (p j).choose_spec.2⟩
  exact ⟨⟨fun _ => false,fun j => (f.full j).choose,fun j => (f.full j).choose_spec⟩,
    fun a => (b a).elim⟩

theorem prescribed (f : Formula) :
    (∃ M, Near f 0 M .x .y ∧ (3 : ℕ∞) < ell (f.graph 0) M) ↔ f.Sat := by
  constructor
  · rintro ⟨M,h,b⟩
    exact decode (n := 0) h (local_iff.mpr ⟨h.valid,b⟩) (.free ((h.left _).mpr rfl))
      (Or.inl rfl) (fun _ p => ((h.left _).mpr rfl (row p)).elim)
  · intro b
    obtain ⟨c,g⟩ := f.choices
    have s : Source (L.x (f := f) (t := 0)) := Or.inl ⟨rfl,rfl⟩
    obtain ⟨M,h,m⟩ := complete (by omega) s c
    exact ⟨M,h,(local_iff.mp ((slow h s m (by omega)).2 (g b))).2⟩

theorem hardness (f : Formula) : (4 : ℕ∞) < worst f.guard4 ↔ f.Sat := by
  change (↑(4 : ℕ) : ℕ∞) < _ ↔ _
  rw [worst_gt]
  constructor
  · rintro ⟨M,v,n⟩
    obtain ⟨_,_,h⟩ := holes v.1 n
    exact sound h v
  · intro b
    obtain ⟨c,g⟩ := f.choices
    have s : Source (L.tip (f := f) (t := 1) 0) := Or.inr ⟨_,rfl⟩
    obtain ⟨M,h,m⟩ := complete le_rfl s c
    exact ⟨M,(slow h s m le_rfl).2 (g b),h.size⟩

theorem exactWorst (f : Formula) :
    (f.Sat → worst f.guard4 = 5) ∧ (¬ f.Sat → worst f.guard4 = 4) := by
  constructor
  · intro b
    refine le_antisymm ?_ (succ_le_enat (i := 4) (f.hardness.mpr b))
    change _ ≤ (↑(5 : ℕ) : ℕ∞)
    rw [← not_lt,worst_gt]
    rintro ⟨M,v,n⟩
    obtain ⟨_,_,h⟩ := holes v.1 n
    exact v.2 (endpoints h ⟨v.1,fun t => v.2 (t.mono (by omega))⟩).2.2
  · intro b
    obtain ⟨c,_⟩ := f.choices
    have s : Source (L.tip (f := f) (t := 1) 0) := Or.inr ⟨_,rfl⟩
    obtain ⟨M,h,m⟩ := complete le_rfl s c
    exact le_antisymm (le_of_not_gt (mt f.hardness.mp b))
      (succ_le_enat ((worst_gt _ 3).mpr ⟨M,(slow h s m le_rfl).1,h.size⟩))

theorem perfect (ht : t ≤ 1) (f : Formula) : HasPerfect (f.graph t) := by
  have srcEx : ∃ u : f.L t, Source u := by
    by_cases e : t = 0
    · exact ⟨.x,Or.inl ⟨e,rfl⟩⟩
    exact ⟨.tip ⟨0,by omega⟩,Or.inr ⟨_,rfl⟩⟩
  obtain ⟨u,s⟩ := srcEx
  obtain ⟨c,_⟩ := f.choices
  obtain ⟨M,h,_⟩ := complete ht s c
  have lt : M.card < nu (f.graph t) := by
    apply lt_of_le_of_ne h.valid.le
    intro eq
    rcases s with ⟨_,rfl⟩|⟨i,rfl⟩
    · exact (h.valid.optimal eq 4).2 (uniform h (by simp))
    have e : t = 1 := by have := i.isLt; omega
    subst t
    rw [Subsingleton.elim i 0] at h
    exact (h.valid.optimal eq 5).2 (tipRoute h (h.valid.optimal eq 4)).2.2
  obtain ⟨N,v,n⟩ := maximum (f.graph t)
  have l := h.size
  have a := card_le_univ (rows N)
  rw [v.nr] at a
  exact ⟨N,v,eq_univ_of_card _ (by rw [v.nr]; omega),
    eq_univ_of_card _ (by rw [v.nc,← f.balance]; omega)⟩

theorem baseCosts {M : f.E 0} {u : f.L 0} {w : f.R 0} (h : Near f 0 M u w) :
    ell (f.graph 0) M ≤ 4 ∧ (u = .x → w ≠ .y → ell (f.graph 0) M ≤ 3) := by
  refine ⟨(ell_le (k := 4)).mpr (uniform h (fun i => Fin.elim0 i)),?_⟩
  rintro rfl ne
  exact (ell_le (k := 3)).mpr (prescribedBound h ne)

theorem costFive {M : f.E 1} (v : Valid f.guard4 M) (n : M.card+1 = Fintype.card (f.L 1))
    (l : (4 : ℕ∞) < ell f.guard4 M) : Near f 1 M (.tip 0) .y ∧ ell f.guard4 M = 5 := by
  obtain ⟨u,w,h⟩ := holes v n
  obtain ⟨rfl,rfl,b⟩ := endpoints h ((local_iff (k := 4)).mpr ⟨v,l⟩)
  exact ⟨h,le_antisymm ((ell_le (k := 5)).mpr b) (succ_le_enat (i := 4) l)⟩

/-- The input need not already satisfy the two sign bounds. -/
theorem reduction (f : Formula) (t : f.Three) :
    f.clone.Three ∧ f.clone.Distinct ∧ f.clone.Bounded ∧
    Nonempty (Order f.clone.guard4) ∧ Connected f.clone.guard4 ∧ HasPerfect f.clone.guard4 ∧
    ((4 : ℕ∞) < worst f.clone.guard4 ↔ f.Sat) ∧
    (f.Sat → worst f.clone.guard4 = 5) ∧ (¬ f.Sat → worst f.clone.guard4 = 4) := by
  exact ⟨f.cloneThree t,f.cloneDistinct,f.cloneBounded,⟨elimination f.cloneBounded 1⟩,
    f.clone.connected 1,f.clone.perfect le_rfl,f.clone.hardness.trans f.cloneSat,
    fun h => f.clone.exactWorst.1 (f.cloneSat.mpr h),
    fun h => f.clone.exactWorst.2 (mt f.cloneSat.mp h)⟩

end Formula
end Guard
end Matching
