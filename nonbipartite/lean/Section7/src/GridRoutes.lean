module
public import SplitGrid

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Grid

open Site
variable {m k n : ℕ} {p : 0 < k}

structure Routing (m n : ℕ) where
  src : Fin n ↪o Fin m
  dst : Fin n ↪o Fin m
  bound : n ≤ m

variable (R : Routing m n)

def lane (i : Fin n) (r c : ℕ) :=
  (r = (R.src i).val ∧ c ≤ m-1-i.val) ∨
  (c = m-1-i.val ∧ (R.src i).val ≤ r ∧ r ≤ m+(R.dst i).val) ∨
  (r = m+(R.dst i).val ∧ m-1-i.val ≤ c)

def track (_p : 0 < k) (i : Fin n) : Site m k → Prop
  | cell _ r c => lane R i r.val c.val
  | arm false j h => h.val = 2*k-1 ∧ j = R.src i
  | arm true j h => h.val = 2*k-1 ∧ j = R.dst i
  | base _ => False

def level : Site m k → ℕ
  | cell _ r c => r.val+c.val+1
  | arm false j _ => j.val
  | arm true j _ => m+j.val+m+1
  | base _ => 0

theorem separate {a : Site m k} {i j} (l : track R p i a) (r : track R p j a) : i = j := by
  cases a with
  | base => contradiction
  | arm s u h =>
    cases s
    · exact R.src.injective (l.2.symm.trans r.2)
    exact R.dst.injective (l.2.symm.trans r.2)
  | cell o a b =>
    have size := R.bound
    simp only [track,lane] at l r
    rcases lt_trichotomy i j with e|e|e
    · have := R.src.strictMono e
      have := R.dst.strictMono e
      omega
    · exact e
    have := R.src.strictMono e
    have := R.dst.strictMono e
    omega

theorem uniqueLevel {i} {a b : Site m k} (l : track R p i a) (r : track R p i b)
    (s : out a ↔ out b) (t : level a = level b) : a = b := by
  have size := R.bound
  cases a with
  | base => contradiction
  | arm z j h =>
    cases b with
    | base => contradiction
    | cell => cases z <;> simp only [track,lane,level] at l r t <;> omega
    | arm w u v =>
      cases z <;> cases w <;> simp [track,out,Fin.ext_iff] at l r s ⊢ <;> omega
  | cell o x y =>
    cases b with
    | base => contradiction
    | arm z j h => cases z <;> simp only [track,lane,level] at l r t <;> omega
    | cell f u v =>
      have e : o = f := by cases o <;> cases f <;> simp_all only [out,Bool.false_eq_true,iff_false,not_true_eq_false]
      subst f
      simp only [track,lane,level] at l r t
      congr 1 <;> omega

theorem neighbor {i} {a b : Site m k} (l : track R p i a) (r : track R p i b)
    (s : out a) (t : ¬ out b) (d : level b = level a+1) : wire p a b := by
  have size := R.bound
  cases a with
  | base => contradiction
  | arm z j h =>
    cases z <;> [skip; contradiction]
    cases b with
    | base => contradiction
    | arm w => cases w <;> simp [out,track,level] at l r t d; omega
    | cell w =>
      cases w <;> [skip; exact (t rfl).elim]
      simp only [track,level,lane,wire] at l r d ⊢
      omega
  | cell z =>
    cases z <;> [contradiction; skip]
    cases b with
    | base => contradiction
    | arm w =>
      cases w <;> [exact (t rfl).elim; skip]
      simp only [track,level,lane,wire] at l r d ⊢
      omega
    | cell w =>
      cases w <;> [skip; exact (t rfl).elim]
      simp only [track,level,lane,wire] at l r d ⊢
      omega

theorem atLevel (p : 0 < k) (i : Fin n) (h : ℕ) (o : Bool)
    (lo : (R.src i).val < h) (hi : h ≤ m+(R.dst i).val+m) :
    ∃ v : Site m k, track R p i v ∧ level v = h ∧ (out v ↔ o = true) := by
  have size := R.bound
  let a := (R.src i).val
  let b := m+(R.dst i).val
  let c := m-1-i.val
  have go (u v : ℕ) (x : u < 2*m) (y : v < m) (e : u+v+1 = h) (q : lane R i u v) :
      ∃ w : Site m k, track R p i w ∧ level w = h ∧ (out w ↔ o = true) :=
    ⟨cell o ⟨u,x⟩ ⟨v,y⟩,q,e,Iff.rfl⟩
  by_cases j : h ≤ a+c+1
  · exact go a (h-a-1) (by omega) (by omega) (by omega) (Or.inl ⟨rfl,by omega⟩)
  by_cases t : h ≤ b+c+1
  · exact go (h-c-1) c (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
  exact go b (h-b-1) (by omega) (by omega) (by omega) (Or.inr (Or.inr ⟨rfl,by omega⟩))

theorem forward {a : Site m k} {i} (u : track R p i a) (f : out a) :
    ∃ b, track R p i b ∧ ¬ out b ∧ level b = level a+1 := by
  have lim : (R.src i).val ≤ level a ∧ level a ≤ m+(R.dst i).val+m := by
    cases a with
    | base => contradiction
    | arm s => cases s <;> simp [track,out,level] at u f ⊢; omega
    | cell => simp only [track,lane,level] at u ⊢; omega
  by_cases e : level a = m+(R.dst i).val+m
  · exact ⟨tip p true (R.dst i),⟨rfl,rfl⟩,by simp [tip,out],by rw [e]; rfl⟩
  obtain ⟨b,r,t,w⟩ := atLevel R p i (level a+1) false (by omega) (by omega)
  exact ⟨b,r,fun g => Bool.false_ne_true (w.mp g),t⟩

theorem backward {b : Site m k} {i} (u : track R p i b) (f : ¬ out b) :
    ∃ a, track R p i a ∧ out a ∧ level b = level a+1 := by
  have lim : (R.src i).val < level b ∧ level b ≤ m+(R.dst i).val+m+1 := by
    cases b with
    | base => contradiction
    | arm s => cases s <;> simp [track,out,level] at u f ⊢; omega
    | cell => simp only [track,lane,level] at u ⊢; omega
  by_cases e : level b = (R.src i).val+1
  · exact ⟨tip p false (R.src i),⟨rfl,rfl⟩,rfl,e⟩
  obtain ⟨a,r,t,w⟩ := atLevel R p i (level b-1) true (by omega) (by omega)
  exact ⟨a,r,w.mpr rfl,by omega⟩

def flow (p : 0 < k) (a b : Site m k) :=
  (∃ i, track R p i a ∧ track R p i b ∧ out a ∧ ¬ out b ∧ level b = level a+1) ∨
  ∃ r c, a = cell true r c ∧ b = cell false r c ∧ ∀ i, ¬ lane R i r.val c.val

theorem flowRight {a b c : Site m k} (h : flow R p a b) (q : flow R p a c) : b = c := by
  rcases h with ⟨i,u,v,_,f,t⟩|⟨r,d,rfl,rfl,n⟩ <;>
    rcases q with ⟨j,l,w,_,g,s⟩|⟨x,y,e,rfl,z⟩
  · obtain rfl := separate R u l
    exact uniqueLevel R v w (iff_of_false f g) (t.trans s.symm)
  · subst a; exact (z i u).elim
  · exact (n j l).elim
  cases e; rfl

theorem flowLeft {a b c : Site m k} (h : flow R p a b) (q : flow R p c b) : a = c := by
  rcases h with ⟨i,u,v,f,_,t⟩|⟨r,d,rfl,rfl,n⟩ <;>
    rcases q with ⟨j,l,w,g,_,s⟩|⟨x,y,rfl,e,z⟩
  · obtain rfl := separate R v w
    exact uniqueLevel R u l (iff_of_true f g) (by omega)
  · subst b; exact (z i v).elim
  · exact (n j w).elim
  cases e; rfl

theorem routed (p : 0 < k) {A B : Finset (Fin m)}
    (L : Set.range R.src = (↑A : Set (Fin m))) (D : Set.range R.dst = (↑B : Set (Fin m))) :
    ∃ M, PM (network m p) (target p A B) M := by
  have included {v : Site m k} {i} (h : track R p i v) : v ∈ target p A B := by
    cases v with
    | base => contradiction
    | cell => exact targetCell
    | arm s j d =>
      rw [targetArm]
      cases s
      · exact ⟨h.1,show j ∈ (↑A : Set (Fin m)) by rw [← L]; exact ⟨_,h.2.symm⟩⟩
      exact ⟨h.1,show j ∈ (↑B : Set (Fin m)) by rw [← D]; exact ⟨_,h.2.symm⟩⟩
  have idle {v : Site m k} (s : v ∈ target p A B) (u : ¬ ∃ i, track R p i v) :
      ∃ o r c, v = cell o r c ∧ ∀ i, ¬ lane R i r.val c.val := by
    cases v with
    | base => simp [target,K,pins,tip] at s
    | cell o a b => exact ⟨o,a,b,rfl,fun i t => u ⟨i,t⟩⟩
    | arm a j d =>
      obtain ⟨l,h⟩ := targetArm.mp s
      cases a
      · obtain ⟨i,rfl⟩ := (show j ∈ Set.range R.src by rw [L]; exact h)
        exact (u ⟨i,l,rfl⟩).elim
      obtain ⟨i,rfl⟩ := (show j ∈ Set.range R.dst by rw [D]; exact h)
      exact (u ⟨i,l,rfl⟩).elim
  apply orient out (flow R p)
  · rintro a b (⟨i,l,r,f,g,t⟩|⟨u,v,rfl,rfl,_⟩)
    · exact ⟨Or.inl (neighbor R l r f g t),f,g,included l,included r⟩
    exact ⟨Or.inl (Or.inl ⟨rfl,rfl⟩),rfl,Bool.false_ne_true,targetCell,targetCell⟩
  · intro a s f
    suffices ∃ b, flow R p a b from
      this.elim fun b e => ⟨b,e,fun _ q => flowRight R q e⟩
    by_cases q : ∃ i, track R p i a
    · obtain ⟨i,u⟩ := q
      obtain ⟨b,v,g,t⟩ := forward R u f
      exact ⟨b,Or.inl ⟨_,u,v,f,g,t⟩⟩
    obtain ⟨o,r,c,rfl,n⟩ := idle s q
    obtain rfl : o = true := f
    exact ⟨_,Or.inr ⟨r,c,rfl,rfl,n⟩⟩
  intro b s g
  suffices ∃ a, flow R p a b from
    this.elim fun a e => ⟨a,e,fun _ q => flowLeft R q e⟩
  by_cases q : ∃ i, track R p i b
  · obtain ⟨i,v⟩ := q
    obtain ⟨a,u,f,t⟩ := backward R v g
    exact ⟨a,Or.inl ⟨_,u,v,f,g,t⟩⟩
  obtain ⟨o,r,c,rfl,n⟩ := idle s q
  cases o
  · exact ⟨_,Or.inr ⟨r,c,rfl,rfl,n⟩⟩
  exact (g rfl).elim

theorem signature (p : 0 < k) (A B : Finset (Fin m)) :
    (∃ M, PM (network m p) (target p A B) M) ↔ A.card = B.card := by
  refine ⟨fun ⟨_,h⟩ => necessary h,fun eq => ?_⟩
  let W : Routing m A.card := ⟨A.orderEmbOfFin rfl,B.orderEmbOfFin eq.symm,
    by simpa using card_le_univ A⟩
  exact routed W p (A.range_orderEmbOfFin _) (B.range_orderEmbOfFin _)

end Blossom.Grid
