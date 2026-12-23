module
public import Alternation

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
variable {V : Type} {G M F A B U : Edges V} {e f : Finset V} {x y : V} {n r c : ℕ}

def ell (G M : Edges V) :=
  if p : ∃ t, ∃ A, Aug G M A ∧ A.card = t then Nat.find p else nu G + 1

theorem Aug.bound (p : Aug G M A) : ell G M ≤ A.card := by
  have w : ∃ t, ∃ B, Aug G M B ∧ B.card = t := ⟨_,A,p,rfl⟩
  rw [ell,dite_eq_left w]
  exact Nat.find_min' w ⟨A,p,rfl⟩

theorem shortest (m : Match G M) (l : M.card < nu G) :
    ∃ A, Aug G M A ∧ A.card = ell G M := by
  obtain ⟨F,u⟩ := maximum G
  obtain ⟨A,_,p⟩ := more u.toMatch m (l.trans_eq u.size.symm)
  have w : ∃ t, ∃ B, Aug G M B ∧ B.card = t := ⟨_,A,p,rfl⟩
  rw [ell,dite_eq_left w]
  exact Nat.find_spec w

theorem charge (m : Match G M) (u : Match G F) :
    (F.card-M.card)*ell G M ≤ (F \ M).card :=
  chargeAux m u (fun _ _ h => h.bound)

theorem charging (m : Match G M) : (nu G-M.card)*ell G M ≤ nu G := by
  obtain ⟨F,u⟩ := maximum G
  rw [← u.size]
  exact (charge m u.toMatch).trans (card_le_card sdiff_subset)

def Local (G : Edges V) (r : ℕ) (M : Edges V) :=
  Match G M ∧ ∀ A, Aug G M A → r < A.card

theorem localIff (m : Match G M) (l : M.card < nu G) :
    Local G r M ↔ r < ell G M := by
  obtain ⟨A,p,e⟩ := shortest m l
  exact ⟨fun t => (t.2 A p).trans_eq e,fun t => ⟨m,fun _ u => t.trans_le u.bound⟩⟩

theorem MaxM.localAt (u : MaxM G M) (r : ℕ) : Local G r M := by
  refine ⟨u.toMatch,fun A p => ?_⟩
  obtain ⟨F,f,z,_⟩ := p.flip u.toMatch
  have := f.le
  rw [z,u.size] at this
  omega

theorem forcedSize (m : Local G (nu G-c) M) (l : 2*c-1 ≤ nu G) :
    nu G-M.card ≤ 1 := by
  by_contra! bad
  have t := (localIff m.1 (by omega)).mp m
  have := (Nat.mul_le_mul_right (ell G M) (show 2 ≤ nu G-M.card by omega)).trans (charging m.1)
  omega

def best (G : Edges V) (s : ℕ) (M : Edges V) :=
  ((matchings G).filter fun F => F.card = s).sup (fun F => (F ∩ M).card)

theorem bestLe (bound : ∀ F, Match G F → F.card = n → (F ∩ M).card ≤ r) :
    best G n M ≤ r :=
  Finset.sup_le fun F h => bound F (memM.mp (mem_filter.mp h).1) (mem_filter.mp h).2

theorem bestGe (h : Match G F) (s : F.card = n) (M : Edges V) :
    (F ∩ M).card ≤ best G n M :=
  Finset.le_sup (f := fun K => (K ∩ M).card) (mem_filter.mpr ⟨memM.mpr h,s⟩)

structure Step (G M F : Edges V) : Prop extends Match G F where
  size : F.card = M.card+1
  cost : (F \ M).card = ell G M

theorem stepExists (h : Match G M) (s : M.card < nu G) : ∃ F, Step G M F := by
  obtain ⟨A,p,l⟩ := shortest h s
  obtain ⟨F,f,k,z⟩ := p.flip h
  exact ⟨_,f,k,z.trans l⟩

theorem overlapSum (m : Match G M) (l : M.card < nu G) :
    ell G M + best G (M.card+1) M = M.card+1 := by
  obtain ⟨F,f⟩ := stepExists m l
  have s := bestGe f.toMatch f.size M
  have z := card_sdiff_add_card_inter F M
  rw [f.cost,f.size] at z
  have t : best G (M.card+1) M ≤ M.card+1-ell G M := by
    apply bestLe
    intro K k eq
    have u := charge m k
    rw [eq,Nat.add_sub_cancel_left,one_mul] at u
    have := card_sdiff_add_card_inter K M
    omega
  omega

theorem overlap (m : Match G M) (l : M.card < nu G) :
    ell G M = M.card+1-best G (M.card+1) M := by
  have := overlapSum m l
  omega

theorem test (m : Match G M) (s : M.card+1 = nu G) (cp : 0 < c) (cn : c ≤ nu G) :
    nu G-c < ell G M ↔ best G (nu G) M ≤ c-1 := by
  have t := overlapSum m (by omega)
  rw [s] at t
  omega

theorem twoStep (m : Match G M) (u : Step G M F) (v : Step G F B) :
    2*ell G M ≤ (B \ M).card ∧ (B \ M).card ≤ ell G M + ell G F := by
  have b := charge m v.toMatch
  rw [v.size,u.size,show M.card+1+1-M.card=2 by omega] at b
  have l : B \ M ⊆ (F \ M) ∪ (B \ F) := by
    intro e
    simp only [mem_sdiff,mem_union]
    tauto
  exact ⟨b,(card_le_card l).trans ((card_union_le _ _).trans (by rw [u.cost,v.cost]))⟩

def R (G : Edges V) :=
  ((matchings G).filter fun M => M.card+1 = nu G).sup (ell G)

theorem Riff : r < R G ↔ ∃ M, Match G M ∧ M.card+1 = nu G ∧ r < ell G M := by
  simp only [R,Finset.lt_sup_iff,mem_filter,memM]
  grind

theorem Rle (G : Edges V) : R G ≤ nu G := by
  refine Finset.sup_le fun M h => ?_
  obtain ⟨k,s⟩ := mem_filter.mp h
  have := overlapSum (memM.mp k) (by omega)
  omega

def beta (G : Edges V) (r : ℕ) := Nat.find (show ∃ n, ∃ M, Local G r M ∧ M.card = n by
  obtain ⟨M,m⟩ := maximum G
  exact ⟨_,_,m.localAt r,rfl⟩)

theorem attain (G : Edges V) (r : ℕ) : ∃ M, Local G r M ∧ M.card = beta G r := by
  unfold beta
  exact Nat.find_spec (p := fun n => ∃ M, Local G r M ∧ M.card = n) _

theorem betaLe (h : Local G r M) : beta G r ≤ M.card := by
  unfold beta
  exact Nat.find_min' _ ⟨_,h,rfl⟩

theorem liftDrop {M : Edges V} (h : Local G r M) (s : M.card < nu G) : r < R G := by
  have t := (localIff h.1 s).mp h
  by_cases w : M.card+1 = nu G
  · exact Riff.mpr ⟨_,h.1,w,t⟩
  obtain ⟨F,u⟩ := stepExists h.1 s
  have l : F.card < nu G := by rw [u.size]; omega
  obtain ⟨B,v⟩ := stepExists u.toMatch l
  have := twoStep h.1 u v
  exact liftDrop ((localIff u.toMatch l).mpr (show r < ell G F by omega)) l
termination_by nu G-M.card
decreasing_by rw [u.size]; omega

theorem strictDrop (G : Edges V) (r : ℕ) : beta G r < nu G ↔ r < R G := by
  constructor
  · obtain ⟨M,h,l⟩ := attain G r
    exact fun z => liftDrop h (l.trans_lt z)
  intro h
  obtain ⟨M,m,l,t⟩ := Riff.mp h
  exact (betaLe ((localIff m (by omega)).mpr t)).trans_lt (by omega)

end TopEnd
