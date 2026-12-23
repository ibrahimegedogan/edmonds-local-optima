module
public import GuardRouting

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Guard
namespace Formula
variable {n : ℕ}

def rotate (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem rotInj : Function.Injective (rotate (n := n)) := by
  intro i j h
  have := congrArg Fin.val h
  unfold rotate at this
  split at this <;> split at this <;> simp at this <;> omega

theorem around (P : Fin n → Prop) (h : ∀ i, P i → P (rotate i))
    (i j : Fin n) (p : P i) : P j := by
  have up (u v : Fin n) (l : u.val ≤ v.val) (q : P u) : P v := by
    obtain ⟨a,ha⟩ := v
    simp only at l
    induction a,l using Nat.le_induction with
    | base => exact q
    | succ a l ih =>
      have e := h ⟨a,by omega⟩ (ih (by omega))
      simpa [rotate,ha] using e
  have pos := i.isLt
  let last : Fin n := ⟨n-1,by omega⟩
  have r := h last (up i last (by unfold last; simp; omega) p)
  apply up ⟨0,by omega⟩ j (Nat.zero_le _)
  simpa [rotate,last,show ¬ n-1+1 < n by omega] using r

variable (f : Formula)
abbrev Fiber (i : f.X) := {o : f.O // f.var o = i}
def numbering (i : f.X) := Fintype.equivFin (f.Fiber i)
def turn (i : f.X) (o : f.Fiber i) := (f.numbering i).symm (rotate (f.numbering i o))
def next (o : f.O) := (f.turn (f.var o) ⟨o,rfl⟩).val

theorem nextVar (o : f.O) : f.var (f.next o) = f.var o := (f.turn _ ⟨o,rfl⟩).property

theorem nextAt {i : f.X} (o : f.Fiber i) : f.next o.val = (f.turn i o).val := by
  rcases o with ⟨o,rfl⟩; rfl

theorem nextInj : Function.Injective f.next := by
  intro o p e
  have t : f.var p = f.var o := by rw [← f.nextVar p,← e,f.nextVar]
  let a : f.Fiber (f.var o) := ⟨o,rfl⟩
  let b : f.Fiber (f.var o) := ⟨p,t⟩
  have eq : f.turn _ a = f.turn _ b := Subtype.ext
    (by rw [← f.nextAt,← f.nextAt]; exact e)
  have l := (f.numbering _).symm.injective eq
  exact congrArg Subtype.val ((f.numbering _).injective (rotInj l))

theorem propagate (P : f.O → Prop) (h : ∀ o, P o → P (f.next o))
    {o p : f.O} (eq : f.var p = f.var o) (l : P o) : P p := by
  let i := f.var o
  let a : f.Fiber i := ⟨o,rfl⟩
  let b : f.Fiber i := ⟨p,eq⟩
  let r := f.numbering i
  have step (j) (q : P (r.symm j).val) : P (r.symm (rotate j)).val := by
    have g := h _ q
    rw [f.nextAt,turn] at g
    simpa [r] using g
  have q := around (fun j => P (r.symm j).val) step (r a) (r b) (by simpa [a] using l)
  simpa [b] using q

abbrev Link := {o : f.O // f.next o ≠ o}
abbrev clone : Formula where
  X := f.O
  J := f.J ⊕ f.Link
  O := f.O ⊕ (f.Link × Bool)
  fx := inferInstance
  fj := inferInstance
  fo := inferInstance
  var := fun
    | .inl o => o
    | .inr (a,true) => a.val
    | .inr (a,false) => f.next a.val
  cl := fun
    | .inl o => .inl (f.cl o)
    | .inr (a,_) => .inr a
  bad := fun
    | .inl o => f.bad o
    | .inr (_,b) => b
  full := by
    rintro (j|a)
    · exact ⟨.inl (f.full j).choose,congrArg Sum.inl (f.full j).choose_spec⟩
    exact ⟨.inr (a,true),rfl⟩
  some := ⟨.inl f.some.some⟩

theorem cloneSat : f.clone.Sat ↔ f.Sat := by
  constructor
  · rintro ⟨σ,h⟩
    have step (o : f.O) (b : σ o = true) : σ (f.next o) = true := by
      by_cases e : f.next o = o
      · rwa [e]
      obtain ⟨u,c,d⟩ := h (.inr ⟨o,e⟩)
      rcases u with i|⟨a,_|_⟩ <;> simp [clone] at c d
      · subst a; exact d
      · subst a; change σ o = false at d; simp [b] at d
    let τ := fun i : f.X => decide (∃ o, f.var o = i ∧ σ o = true)
    have same (o : f.O) : τ (f.var o) = σ o := by
      apply Bool.eq_iff_iff.mpr
      simp only [τ,decide_eq_true_eq]
      exact ⟨fun ⟨_,e,p⟩ => f.propagate (fun v => σ v = true) step e.symm p,
        fun p => ⟨_,rfl,p⟩⟩
    refine ⟨τ,fun j => ?_⟩
    obtain ⟨u,c,d⟩ := h (.inl j)
    rcases u with o|⟨a,b⟩ <;> simp [clone] at c
    exact ⟨o,c,by rw [same]; exact d⟩
  · rintro ⟨σ,h⟩
    refine ⟨fun o => σ (f.var o),?_⟩
    rintro (j|a)
    · obtain ⟨o,c,g⟩ := h j
      exact ⟨.inl o,congrArg Sum.inl c,g⟩
    cases e : σ (f.var a.val) with
    | false => exact ⟨.inr (a,true),rfl,by simp [e]⟩
    | true => exact ⟨.inr (a,false),rfl,by simp [f.nextVar,e]⟩

theorem cloneDistinct : f.clone.Distinct := by
  rintro (o|⟨a,_|_⟩) (p|⟨b,_|_⟩) h e <;> simp [clone] at h e ⊢
  all_goals first | exact e | exact h | subst b; exact (a.property (by first | exact e | exact e.symm)).elim

theorem cloneThree (h : f.Three) : f.clone.Three := by
  rintro (j|a)
  · have sub : (univ.filter fun o => f.clone.cl o = .inl j) ⊆
        embedL _ (univ.filter fun o => f.cl o = j) := by
      rintro (o|⟨b,c⟩) <;> simp [clone]
    convert (card_le_card sub).trans (show _ ≤ 3 from ?_) using 1
    · congr 3
    · rw [el_size]; exact h j
  · have sub : (univ.filter fun o => f.clone.cl o = .inr a) ⊆
        {Sum.inr (a,true),Sum.inr (a,false)} := by
      rintro (o|⟨b,_|_⟩) <;> simp [clone]
    convert (card_le_card sub).trans (show _ ≤ 3 from ?_) using 1
    · congr 3
    · exact card_le_two.trans (by omega)

theorem cloneBounded : f.clone.Bounded := by
  intro i
  change f.O at i
  have atMost (b : Bool) : ((f.clone.conflicts i b).erase (.inl i)).card ≤ 1 := by
    rw [card_le_one]
    rintro (o|⟨a,_|_⟩) h (p|⟨d,_|_⟩) g <;> simp [conflicts,clone] at h g ⊢
    all_goals first
      | exact Subtype.ext (f.nextInj (h.1.trans g.1.symm))
      | exact Subtype.ext (h.1.trans g.1.symm)
      | grind
  refine ⟨!(f.bad i),?_,?_⟩
  · have l := atMost (!(f.bad i))
    rw [erase_eq_of_notMem (by simp [conflicts,clone])] at l
    exact l
  · have l := atMost (!(!f.bad i))
    have q : Sum.inl i ∈ f.clone.conflicts i (!(!f.bad i)) := by simp [conflicts,clone]
    have := card_erase_add_one q
    omega

end Formula
end Guard
end Matching
