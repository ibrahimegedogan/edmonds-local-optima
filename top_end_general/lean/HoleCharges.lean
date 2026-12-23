module
public import ExceptionalRows

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {L : Edges V} {zv : Finset V → ℚ} {pot : V → ℚ} {u v : V}

theorem differentNeighbor (c : Connected G S) (k : 2 ≤ S.card) (i : x ∈ S) :
    ∃ y ∈ S, adj G x y := by
  by_contra! h
  have s : Closed G S {x} := by
    refine ⟨singleton_subset_iff.mpr i,?_⟩
    intro a j y b t
    rw [mem_singleton.mp j] at t
    exact (h y b t).elim
  have q := c.2 _ s (singleton_nonempty _)
  rw [← q,card_singleton] at k
  omega

theorem anotherMate (p : Elementary G X) (i : x ∈ X) (j : a ∈ X)
    (n : a ≠ x) (large : 10 < X.card) : ∃ b ∈ X, b ≠ a ∧ adj (Hgraph G X) x b := by
  by_contra! h
  have t : Closed (Hgraph G X) X {x,a} := by
    refine ⟨by simp [insert_subset_iff,i,j],?_⟩
    intro u w b k l
    obtain ⟨F,f,e⟩ := (mem_filter.mp l.2).2
    have m := maxPM f p.1
    obtain ⟨c,ag,d⟩ := matePair m.1 (x := x) (by rw [m.2]; exact i)
    have cv := m.2.subset (memV.mpr ⟨_,d,show c ∈ ({x,c} : Finset V) by simp⟩)
    have ca : c = a := by_contra fun ne => h c cv ne ⟨ag.1,mem_filter.mpr ⟨f.sub d,_,f,d⟩⟩
    subst c
    have eq := m.1.uniq e d (mem_insert_self _ _) w
    rw [← eq]; simp
  have eq := p.2.2 _ t ⟨_,mem_insert_self _ _⟩
  rw [← eq,card_pair n.symm] at large
  omega

theorem deletableOutside (p : Elementary G X) (i : a ∈ X) (j : b ∈ X)
    (k : b ∉ rows G X a) : a ≠ b ∧ HasPM G (X \ {a,b}) := by
  have n := mt (onComponent p.1 p.2 (Subset.refl _) i j).mp k
  exact ⟨fun h => n (.inl h),by_contra fun h => n (.inr h)⟩

theorem optimumSingle (d : Dual G X L (pmVec M) pot zv) (val : tau X L pot zv ≤ 1)
    (p : PM G X F) (i : e ∈ M) (j : e ∈ F) (k : S ∈ L) (pos : 0 < zv S) :
    (boundary F S).card = 1 := by
  have ge : 1 ≤ ∑ f ∈ F, pmVec M f := by
    have q := single_le_sum (f := pmVec M) (fun f t => (d.2 _ (p.1.sub t)).1) j
    simpa only [pmVec,i,ite_true] using q
  have le := cutCharge d p k
  have b := oddBoundary p (d.1 S k).1 (d.1 S k).2.1
  have h : (1 : ℚ) ≤ (boundary F S).card := by exact_mod_cast (by omega : 1 ≤ (boundary F S).card)
  exact optimumCross d k p (by linarith [mul_nonneg pos.le (sub_nonneg.mpr h)]) pos

theorem noSingleAllowed (m : PM G (X \ {x,y}) M) (_i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (ok : ScoreOne G X M) (p : PM G X F) (eM : e ∈ M) (eF : e ∈ F)
    (s : S ⊆ X) (o : S.card % 2 = 1) (l : 3 ≤ S.card) (r : 3 ≤ (X \ S).card)
    (c : crosses S e) (u : (boundary F S).card = 1) : (boundary M S).card ≠ 1 := by
  intro t
  have eq := shoreCount m.1 S
  rw [m.2,t,show (X \ {x,y}) ∩ S = S \ {x,y} by ext; simp; grind] at eq
  have h := card_sdiff_add_card_inter S {x,y}
  have both : (x ∈ S ∧ y ∈ S) ∨ (x ∉ S ∧ y ∉ S) := by
    have no : ¬crosses S {x,y} := by unfold crosses; rw [inter_comm]; omega
    rw [pairCross n] at no
    tauto
  have em : e ∈ boundary M S := mem_filter.mpr ⟨eM,c⟩
  have ef : e ∈ boundary F S := mem_filter.mpr ⟨eF,c⟩
  rcases both with ⟨a,b⟩|⟨a,b⟩
  · have mv := m.2.subset.trans sdiff_subset
    have sub : X \ S ⊆ verts M := by rw [m.2]; intro z; simp; grind
    have f := complementBoundary p.1.two p.2.subset S
    have w := complementBoundary m.1.two mv S
    have k := copySole m.1 sub sdiff_subset (w.symm ▸ t) (w.symm ▸ em) p
      (f.symm ▸ ef) (f.symm ▸ u) ok
    omega
  have sub : S ⊆ verts M := by rw [m.2]; intro z; simp; grind
  have k := copySole m.1 sub s t em p ef u ok
  omega

structure Arm (G M : Edges V) (X Ls : Finset V) (x a b : V) (pot : V → ℚ) : Prop where
  root : adj G x a
  edge : adj G a b
  left : a ∈ X
  right : b ∈ X
  selected : {a,b} ∈ M
  extendible : ∃ F, PM G X F ∧ {a,b} ∈ F
  nonneg : 0 ≤ pot b
  outside : b ∉ Ls

def Fork (G M : Edges V) (X : Finset V) (x : V) (pot : V → ℚ) :=
  ∃ R a b u v, Arm G M X R x a b pot ∧ Arm G M X R x u v pot ∧
    a ≠ u ∧ ({a,b} : Finset V) ≠ {u,v}

theorem negativeFork (p : Elementary G X) (i : x ∈ X) (m : PM G (X \ {x,y}) M)
    (j : y ∈ X) (n : x ≠ y) (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S)
    (large : 10 < X.card) (d : Dual G X L (pmVec M) pot zv) (val : tau X L pot zv ≤ 1)
    (neg : 2 * pot x < -1) : Fork G M X x pot := by
  obtain ⟨a,av,h⟩ := differentNeighbor p.2 (by omega) i
  obtain ⟨u,uv,ne,h'⟩ := anotherMate p i av h.1.symm large
  have ag : adj G x a := ⟨h.1,(mem_filter.mp (mem_filter.mp h.2).1).1⟩
  have ug : adj G x u := ⟨h'.1,(mem_filter.mp (mem_filter.mp h'.2).1).1⟩
  let R := rows G X a
  have ar : a ∈ R := mem_insert_self _ _
  have ur : u ∈ R := by
    by_contra k
    obtain ⟨r,t⟩ := deletableOutside p av uv k
    linarith [twoNeighbors d av uv ag ug r t,(d.2 _ ag.2).1,(d.2 _ ug.2).1]
  have k : 2 ≤ R.card := by
    have q := card_le_card (show ({u,a} : Finset V) ⊆ R by simp [insert_subset_iff,ar,ur])
    rwa [card_pair ne] at q
  obtain ⟨U,_,_,_,col,_,size,_,_,links⟩ := exceptionalRows p av rfl k m
    (by simp [insert_subset_iff,i,j]) (card_pair n) ok ns large
  have one (z) (r : z ∈ R) (g : adj G x z) : ∃ b, Arm G M X R x z b pot := by
    obtain ⟨b,bU,t,sel⟩ := links z r
    have bz := (memBlocks.mp col).1.1 bU
    obtain ⟨bv,br⟩ := mem_sdiff.mp bz
    have zv' := (rowBarrier p.1 av).1 r
    obtain ⟨F,f,w⟩ := (mem_filter.mp (elementaryContact p av r bz t).2).2
    obtain ⟨c,cu,l⟩ := differentNeighbor (memBlocks.mp col).2 (by omega) bU
    obtain ⟨cv,cr⟩ := mem_sdiff.mp ((memBlocks.mp col).1.1 cu)
    obtain ⟨zc,q⟩ := deletableOutside p zv' cv (by rw [sameRows p av r]; exact cr)
    have bnd := twoNeighbors d zv' cv (adjSym t) l zc q
    rw [pair_comm b z,show pmVec M {z,b} = 1 by simp [pmVec,sel]] at bnd
    exact ⟨b,g,t,zv',bv,sel,⟨_,maxPM f p.1,w⟩,by linarith [(d.2 _ l.2).1],br⟩
  obtain ⟨b,q⟩ := one a ar ag
  obtain ⟨v,t⟩ := one u ur ug
  refine ⟨R,a,b,u,v,q,t,ne.symm,fun e => ?_⟩
  have h : u ∈ ({a,b} : Finset V) := by rw [e]; simp
  exact q.outside ((mem_singleton.mp ((mem_insert.mp h).resolve_left ne)) ▸ ur)

end General
