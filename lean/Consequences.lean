module
public import Bounds
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

/-- The cut definition of connectedness for a nonempty bipartite graph. -/
def Connected (G : Graph L R) :=
  0 < Fintype.card L + Fintype.card R ∧
  ∀ X : Finset L, ∀ Y : Finset R, (∀ i j, G i j → (i ∈ X ↔ j ∈ Y)) →
    (X = ∅ ∧ Y = ∅) ∨ (X = univ ∧ Y = univ)

theorem Surplus.connected {r : ℕ} (s : Surplus G r) (hr : 1 ≤ r)
    (n : 0 < Fintype.card L) (bal : Fintype.card L = Fintype.card R) :
    Connected G := by
  refine ⟨by omega,?_⟩
  intro X Y e
  have sub : neighbors G X ⊆ Y := by
    intro j h
    obtain ⟨i,p,g⟩ := nb.mp h
    exact (e i j g).mp p
  have rev : neighbors G (univ \ X) ⊆ univ \ Y := by
    intro j h
    obtain ⟨i,p,g⟩ := nb.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,fun q => (mem_sdiff.mp p).2 ((e i j g).mpr q)⟩
  have b := card_le_card sub
  have c := card_le_card rev
  have u := card_sdiff_add_card_eq_card (subset_univ X)
  have v := card_sdiff_add_card_eq_card (subset_univ Y)
  rw [card_univ] at u v
  have l : (univ \ X).card ≤ (neighbors G (univ \ X)).card := by
    rcases (univ \ X).eq_empty_or_nonempty with w|w
    · rw [w,card_empty];omega
    have := s _ w
    omega
  rcases X.eq_empty_or_nonempty with h|h
  · left
    have z : X.card = 0 := card_eq_zero.mpr h
    exact ⟨h,card_eq_zero.mp (by omega)⟩
  · have := s _ h
    right
    exact ⟨eq_univ_of_card _ (by omega),eq_univ_of_card _ (by omega)⟩

namespace SimpleInput
variable {E V : Type} [Fintype E] [Fintype V] (F : SimpleInput E V)
theorem cubic_sizes (cu : F.cubic) (d : ℕ) :
    Fintype.card (PrivatePath.Row E d) =
    Fintype.card (PrivatePath.Col E V d) + Fintype.card V / 2 := by
  have h : (univ : Finset E).card * 2 = (univ : Finset V).card * 3 := by
    apply card_mul_eq_card_mul F.incidence
    · intro e _
      have p : (univ : Finset V).bipartiteAbove F.incidence e = F.ends e := by
        ext i; simp [incidence]
      rw [p,F.two]
    · exact fun i _ => cu i
  rw [card_univ,card_univ] at h
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Nat.mul_add,Nat.mul_one]
  omega
end SimpleInput

namespace Layers.Frame
variable {O : Type} [Fintype O] {s i : ℕ} {F : Frame O s} {W : Edges O O}

theorem exact_layers (v : Valid F.ordinary W) (p : Perfect W) (l : i ≤ d) :
    reached (F.graph d) (witness W d s) i = X O d s i := by
  obtain ⟨a,f,c⟩ := w_run (d := d) v p
  have sub : reached (F.graph d) (witness W d s) i ⊆ X O d s i := by
    rintro (z|u) h
    · exact inX.mpr (walk_lower p (in_reached.mp h))
    · exact (c u ((in_reached.mp h).mono l)).elim
  have t := a.expand (F.surplus d) f l
  rw [show s-1+1=s by have := F.wide;omega] at t
  exact eq_of_subset_of_card_le sub (by rw [Xsize,min_eq_right l];exact t)

/-- The canonical witness has cost three or four after collapsing the layers. -/
theorem reduced_cost {I J : Finset O} (w : F.Design I J W) (d : ℕ) :
    let M := witness W d s
    (∀ i ∈ I, ∀ j ∈ J, F.miss i j) →
      ell F.reduced (trim M) = 4 ∧ ell (F.graph d) M = ↑(d+4) := by
  intro M all
  have l := (local_iff.mp ((w_iff w d).mpr all)).2
  have b := ell_le.mpr (universal_bound (w_valid (d := d) w.valid) (w_run w.valid w.complete).2.1)
  have eq : ell (F.graph d) M = ↑(d+4) := le_antisymm b (succ_le_enat l)
  refine ⟨?_,eq⟩
  have e := exact_cost w.valid w.complete d
  change ell (F.graph d) M = (d : ℕ∞) + ell F.reduced (trim M) at e
  rw [eq] at e
  have fin := (lower w.valid w.complete (ell_le.mp b)).2
  obtain ⟨n,b⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_lt_top _).ne (ell_le.mpr fin))
  rw [← b,← ENat.natCast_add] at e
  have z := ENat.natCast_inj.mp e
  rw [← b,show n=4 by omega]
  rfl

end Layers.Frame

namespace Main
open Layers
variable {h p s : ℕ}

theorem connected (A : Board h) (hp : 1 ≤ p) (ph : p ≤ h) (hk : 3 ≤ k) (hs : 2 ≤ s) :
    Connected (graph A k hp ph hs) := by
  apply (expansion A k hp ph hs).1.connected (by omega)
  · rw [(order h hk hs).1]; omega
  · exact balanced _ _ _

/-- The explicit YES witness uses all padding indices on both sides. -/
theorem yes_witness {A : Board h} (hp : 1 ≤ p) (ph : p ≤ h) (hk : 3 ≤ k) (hs : 2 ≤ s)
    {I J : Finset (Fin h)} (a : I.card = p) (b : J.card = p)
    (e : ∀ i ∈ I, ∀ j ∈ J, A i j) :
    let F := frame A hp ph hs
    ∃ W, F.Design (embedL _ (pad s I)) (embedL _ (pad s J)) W ∧
      let M := Frame.witness W (k-3) s
      Local (graph A k hp ph hs) M k ∧ M.card + 1 = 2*h+k*s ∧
      ell (graph A k hp ph hs) M = ↑(k+1) := by
  intro F
  obtain ⟨u,v,t⟩ := pad_witness hs a b e
  have c : F.P.card = q p s := chosen_size ph s
  let high := Fin (Main.t h s+s+1)
  have g : F.Hole (embedL high (pad s I)) (embedL high (pad s J)) :=
    ⟨by rintro (i|i) z <;> simp [F,frame,low] at z ⊢,
     by rintro (i|i) z <;> simp [F,frame,low] at z ⊢,
     (el_size _ _).trans (u.trans c.symm),(el_size _ _).trans (v.trans c.symm)⟩
  obtain ⟨W,w⟩ := Frame.make_design g
  have z : ∀ i ∈ embedL high (pad s I), ∀ j ∈ embedL high (pad s J), F.miss i j := by
    rintro (i|i) l (j|j) r <;> simp only [el_mem,el_no] at l r
    exact t i l j r
  have eq := (Frame.reduced_cost w (k-3) z).2
  have l := (Frame.w_iff w (k-3)).mpr z
  rw [show k-3+4=k+1 by omega] at eq
  rw [Nat.sub_add_cancel hk] at l
  exact ⟨W,w,l,(Frame.w_near w.valid w.complete).trans (order h hk hs).1,eq⟩
end Main
end Matching
