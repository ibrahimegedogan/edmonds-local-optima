module
public import Layers

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

namespace Layers.Frame
abbrev Base (O : Type) := Unit ⊕ O
variable {O : Type} [Fintype O] {s i n : ℕ} {F : Frame O s}
variable {M : Edges (Row O d s) (Col O d s)} {N : Edges (Base O) (Base O)}

def reduced (F : Frame O s) : Graph (Base O) (Base O)
  | .inl _,.inl _ => False
  | .inl _,.inr j => j ∈ F.P
  | .inr i,.inl _ => i ∈ F.P
  | .inr i,.inr j => ¬ F.miss i j

def root (O : Type) : Base O := .inl ()
def trim (M : Edges (Row O d s) (Col O d s)) : Edges (Base O) (Base O) :=
  pairs fun r j => match r with
    | .inl _ => False
    | .inr i => (Sum.inr i,Sum.inr j) ∈ M

@[simp] theorem in_trim {i : O} {j : Base O} :
    (Sum.inr i,j) ∈ trim M ↔ (Sum.inr i,Sum.inr j) ∈ M := mem_pairs
@[simp] theorem trim_none {u : Unit} {j : Base O} :
    (Sum.inl u,j) ∉ trim M := by simp [trim]
theorem trim_valid (v : Valid (F.graph d) M) : Valid F.reduced (trim M) := by
  constructor
  · rintro (u|i) (b|j) e
    · exact (trim_none e).elim
    · exact (trim_none e).elim
    · exact v.edge (in_trim.mp e)
    · exact v.edge (in_trim.mp e)
  · rintro (u|i) j b a t
    · exact (trim_none a).elim
    exact Sum.inr.inj (v.left (in_trim.mp a) (in_trim.mp t))
  · rintro j (u|i) (w|z) a t
    · exact (trim_none a).elim
    · exact (trim_none a).elim
    · exact (trim_none t).elim
    exact congrArg _ (Sum.inr.inj (v.right (in_trim.mp a) (in_trim.mp t)))

def entry (u : Special d s) : Base O → Row O d s
  | .inl _ => .inl u
  | .inr i => .inr i

theorem trim_edge {u : Special d s} {i j : Base O} (m : (i,j) ∈ trim M) :
    (entry u i,Sum.inr j) ∈ M := by
  cases i with
  | inl => exact (trim_none m).elim
  | inr => exact in_trim.mp m

theorem entry_edge {u : Special d s} {i j : Base O} (l : level u = d) (e : F.reduced i j) :
    F.graph d (entry u i) (.inr j) := by
  rcases i with t|i <;> rcases j with b|j <;> simp [entry,graph,reduced,l] at e ⊢ <;> assumption

theorem cold_trim (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k) (c : F.Cold M) :
    freeL (trim M) = {root O} ∧
      ∀ j, j ∈ freeR (trim M) ↔ Sum.inr j ∈ freeR M := by
  constructor
  · ext (t|i)
    · simp [root]
    · have b : Sum.inr i ∈ rows M := by_contra fun a => c i (.free a)
      obtain ⟨z|j,m⟩ := mem_rows.mp b
      · exact (c i ((c_mate v f l m).mono (by omega))).elim
      have r := row (in_trim.mpr m)
      rw [free_l,mem_singleton]
      exact iff_of_false (not_not.mpr r) (by simp [root])
  · intro j
    rw [free_r,free_r]
    apply not_congr
    constructor
    · intro h
      obtain ⟨u|i,a⟩ := mem_cols.mp h
      · exact (trim_none a).elim
      exact col (in_trim.mp a)
    · intro h
      obtain ⟨u|i,a⟩ := mem_cols.mp h
      · exact ((cold_special v f l c u).2 j a).elim
      exact col (in_trim.mpr a)

/-- Embed any reduced search through a reached last-layer vertex. -/
theorem map_reach {u : Special d s} {z : Base O} (e : level u = d)
    (h : Reach (F.graph d) M d (.inl u)) (free : freeL (trim M) = {root O})
    (r : Reach F.reduced (trim M) n z) :
    Reach (F.graph d) M (n+d) (entry u z) := by
  induction r with
  | @free n i a =>
    have b := free_l.mpr a
    rw [free,mem_singleton] at b
    subst i
    exact h.mono (by omega)
  | step r g m ih =>
    rw [Nat.add_right_comm]
    exact .step ih (entry_edge e g) (trim_edge m)

theorem lift_short (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k)
    (c : F.Cold M) (h : Short F.reduced (trim M) n) :
    Short (F.graph d) M (n+d) := by
  cases n with
  | zero => exact (no_zero _ _ h).elim
  | succ n =>
    obtain ⟨u,e⟩ := top_exists d F.wide
    obtain ⟨a,b⟩ := cold_trim v f l c
    obtain ⟨i,j,r,g,t⟩ := (short_iff (trim_valid v.1)).mp h
    have m := map_reach e (cold_special v f l c u).1 a r
    rw [Nat.add_right_comm]
    exact m.hit v.1 (entry_edge e g) (free_r.mp ((b j).mp (free_r.mpr t)))

theorem in_T {M : Edges L R} {u x : L} : u ∈ T G M x ↔ ∃ b, G x b ∧ (u,b) ∈ M := by simp [T]
theorem in_U {M : Edges L R} {b y : R} : b ∈ U G M y ↔ ∃ i, G i y ∧ (i,b) ∈ M := by simp [U]

/-- Recover a square of missing edges on the low vertices. -/
def Hole (F : Frame O s) (I J : Finset O) :=
  I ⊆ F.low ∧ J ⊆ F.low ∧ I.card = F.P.card ∧ J.card = F.P.card

theorem extract (v : Local (F.graph d) M (d+3)) (f : Near M) :
    ∃ I J, F.Hole I J ∧ ∀ i ∈ I, ∀ j ∈ J, F.miss i j := by
  have c := cold_of_long v f
  obtain ⟨a,b⟩ := cold_trim v f (by omega) c
  have g : freeR (trim M) = {root O} := by
    ext j
    rw [b,y_free v f]
    simp [y,root]
  have t := trim_valid v.1
  have r : (3 : ℕ∞) < ell F.reduced (trim M) := by
    change (↑(3 : ℕ) : ℕ∞) < _
    rw [← not_le,ell_le]
    exact fun p => v.2 ((lift_short v f (by omega) c p).mono (by omega))
  have z := (rectangle t a g (by simp [root,reduced])).mp r
  let A := embedR Unit F.P
  let S := pre (trim M) A
  let W := post (trim M) A
  have ca : A ⊆ cols (trim M) := by
    intro j hj
    by_contra q
    have u := free_r.mpr q
    rw [g,mem_singleton] at u
    subst j
    exact er_no hj
  have ra : A ⊆ rows (trim M) := by
    intro j hj
    by_contra q
    have u := free_l.mpr q
    rw [a,mem_singleton] at u
    subst j
    exact er_no hj
  have cs : S.card = F.P.card := (t.pre_size ca).trans (er_size _ _)
  have cw : W.card = F.P.card := (t.post_size ra).trans (er_size _ _)
  have sz : lefts S = ∅ := by
    ext x
    rw [in_lefts]
    exact iff_of_false (fun h => free_l.mp (by rw [a]; simp [root]) (pre_matched h))
      (notMem_empty _)
  have wz : lefts W = ∅ := by
    ext x
    rw [in_lefts]
    exact iff_of_false (fun h => free_r.mp (by rw [g]; simp [root]) (post_matched h))
      (notMem_empty _)
  have si : (rights S).card = F.P.card := by
    rw [split_card S,sz,card_empty,zero_add] at cs; exact cs
  have wj : (rights W).card = F.P.card := by
    rw [split_card W,wz,card_empty,zero_add] at cw; exact cw
  have hole : ∀ i ∈ rights S, ∀ j ∈ rights W, F.miss i j := by
    intro i hi j hj
    obtain ⟨b,hb,p⟩ := mem_pre.mp (in_rights.mp hi)
    obtain ⟨u,hu,q⟩ := mem_post.mp (in_rights.mp hj)
    have e : F.reduced (root O) b := by
      cases b with
      | inl => exact (er_no hb).elim
      | inr => exact er_mem.mp hb
    have l : F.reduced u (root O) := by
      cases u with
      | inl => exact (er_no hu).elim
      | inr => exact er_mem.mp hu
    by_contra m
    exact z _ (in_T.mpr ⟨b,e,p⟩) _
      (in_U.mpr ⟨u,l,q⟩) m
  obtain ⟨i,h⟩ := card_pos.mp (si.symm ▸ card_pos.mpr F.existsP : 0 < (rights S).card)
  obtain ⟨j,l⟩ := card_pos.mp (wj.symm ▸ card_pos.mpr F.existsP : 0 < (rights W).card)
  exact ⟨_,_,⟨fun x a => (F.support (hole x a j l)).1,
    fun y b => (F.support (hole i h y b)).2,si,wj⟩,hole⟩

end Layers.Frame
end Matching
