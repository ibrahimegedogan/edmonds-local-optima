module
public import VaryingGap
public import ColorClasses

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

theorem extend_maximal (v : Valid G M) : ∃ N, Local G N 1 ∧ M ⊆ N := by
  obtain ⟨N,h,b⟩ := exists_max_image (family (fun N => Valid G N ∧ M ⊆ N)) card
    ⟨M,mem_family.mpr ⟨v,Subset.rfl⟩⟩
  obtain ⟨u,s⟩ := mem_family.mp h
  refine ⟨N,local_intro u ?_,s⟩
  intro n i j lt t e
  have : n = 0 := by omega
  subst n
  have f := reach_zero.mp t
  by_contra g
  have z := b (insert (i,j) N) (mem_family.mpr ⟨u.add e f g,s.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem (fun p => f (row p))] at z
  omega

/-- Finite undirected simple graphs, with edges themselves as indices.
The two distinct endpoints determine an edge uniquely. -/
structure SimpleInput (E V : Type) where
  ends : E → Finset V
  two : ∀ e, (ends e).card = 2
  simple : Function.Injective ends

namespace SimpleInput
variable {E V : Type} [Fintype E] [Fintype V] (F : SimpleInput E V)
def incidence : Graph E V := fun e i => i ∈ F.ends e
def adj (i j : V) := i ≠ j ∧ ∃ e, F.incidence e i ∧ F.incidence e j
def hood (i : V) := insert i (univ.filter (F.adj i))
def packing (S : Finset V) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ F.hood i, z ∈ F.hood j → i = j
def rho : ℕ := (univ.filter F.packing).sup card
def cubic := ∀ i, (univ.filter fun e => F.incidence e i).card = 3
def code := ∃ S, F.packing S ∧ S.biUnion F.hood = univ

omit [Fintype E] in
@[simp] theorem hood_mem {i j : V} : j ∈ F.hood i ↔ j = i ∨ F.adj i j := by simp [hood]

omit [Fintype E] [Fintype V] in
theorem endpoints {i j : V} {e : E} (ne : i ≠ j) (a : F.incidence e i) (b : F.incidence e j) :
    F.ends e = {i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset a (singleton_subset_iff.mpr b)
  · rw [F.two,card_pair ne]

omit [Fintype E] [Fintype V] in
theorem other {i : V} {e : E} (_a : F.incidence e i) :
    ∃ j, i ≠ j ∧ F.incidence e j := by
  by_contra! n
  have u : F.ends e ⊆ {i} := by
    intro j p
    exact mem_singleton.mpr (by_contra fun h => n j (Ne.symm h) p)
  have := card_le_card u
  rw [F.two,card_singleton] at this
  omega

omit [Fintype E] [Fintype V] in
theorem forced {M : Edges E V} (v : Local F.incidence M 1) {i j : V} {e : E}
    (f : i ∉ cols M) (ne : i ≠ j) (a : F.incidence e i) (b : F.incidence e j) :
    (e,j) ∈ M := by
  have h : e ∈ rows M := by_contra fun g =>
    v.2 ((Reach.free (n := 0) g).hit v.1 a f)
  obtain ⟨z,p⟩ := mem_rows.mp h
  have g := v.1.edge p
  unfold incidence at g
  rw [F.endpoints ne a b,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl
  · exact (f (col p)).elim
  · exact p

omit [Fintype E] in
theorem packing_free {M : Edges E V} (v : Local F.incidence M 1) :
    F.packing (freeR M) := by
  intro i a j b z u w
  have fi := free_r.mp a
  have fj := free_r.mp b
  rcases (F.hood_mem.mp u) with rfl|⟨ne,e,h,t⟩ <;>
    rcases (F.hood_mem.mp w) with rfl|⟨nj,g,r,s⟩
  · rfl
  · exact (fi (col (F.forced v fj nj r s))).elim
  · exact (fj (col (F.forced v fi ne h t))).elim
  · have eq := v.1.right (F.forced v fi ne h t) (F.forced v fj nj r s)
    subst g
    have l := F.endpoints ne h t
    have m : j ∈ F.ends e := r
    rw [l,mem_insert,mem_singleton] at m
    exact (m.resolve_right nj).symm

theorem avoid {S : Finset V} (a : F.packing S) :
    ∃ M, Local F.incidence M 1 ∧ S ⊆ freeR M := by
  let D := pairs (fun e j => j ∉ S ∧ F.incidence e j ∧ ∃ i ∈ S, F.incidence e i)
  have v : Valid F.incidence D := by
    constructor
    · exact fun _ _ p => (mem_pairs.mp p).2.1
    · intro e i j p q
      obtain ⟨_,b,_⟩ := mem_pairs.mp p
      obtain ⟨_,c,k,h,g⟩ := mem_pairs.mp q
      by_contra ne
      have u : k ∈ F.ends e := g
      rw [F.endpoints ne b c,mem_insert,mem_singleton] at u
      rcases u with rfl|rfl
      · exact (mem_pairs.mp p).1 h
      · exact (mem_pairs.mp q).1 h
    · intro j e g p q
      obtain ⟨d,b,i,w,h⟩ := mem_pairs.mp p
      obtain ⟨_,c,k,m,z⟩ := mem_pairs.mp q
      have ne : i ≠ j := fun eq => d (eq ▸ w)
      have nk : k ≠ j := fun eq => d (eq ▸ m)
      have eq := a i w k m j (F.hood_mem.mpr (.inr ⟨ne,e,h,b⟩))
        (F.hood_mem.mpr (.inr ⟨nk,g,z,c⟩))
      subst k
      exact F.simple ((F.endpoints ne h b).trans (F.endpoints ne z c).symm)
  obtain ⟨M,u,sub⟩ := extend_maximal v
  refine ⟨_,u,?_⟩
  intro i hi
  apply free_r.mpr
  intro p
  obtain ⟨e,h⟩ := mem_cols.mp p
  have g := u.1.edge h
  obtain ⟨j,ne,b⟩ := F.other g
  have f : j ∉ S := fun w => ne (a i hi j w j (F.hood_mem.mpr (.inr ⟨ne,e,g,b⟩))
    (F.hood_mem.mpr (.inl rfl)))
  have d : (e,j) ∈ D := mem_pairs.mpr ⟨f,b,i,hi,g⟩
  exact ne (u.1.left h (sub d))

omit [Fintype E] in
theorem max_pack : ∃ S, F.packing S ∧ S.card = F.rho := by
  have n : (univ.filter F.packing).Nonempty :=
    ⟨∅,by simp [packing]⟩
  obtain ⟨S,h,b⟩ := exists_max_image _ card n
  exact ⟨_,(mem_filter.mp h).2,le_antisymm (le_sup (f := card) h) (Finset.sup_le b)⟩

theorem subdivision : beta F.incidence 1 = Fintype.card V - F.rho := by
  obtain ⟨M,v,c⟩ := minimum F.incidence 1
  obtain ⟨S,h,b⟩ := F.max_pack
  obtain ⟨N,u,s⟩ := F.avoid h
  have a : (freeR M).card ≤ F.rho := le_sup (f := card)
    (mem_filter.mpr ⟨mem_univ _,F.packing_free v⟩)
  have := card_le_card s
  have := v.1.fc
  have := u.1.fc
  have := u.le
  omega

theorem hood_four (cu : F.cubic) (i : V) : (F.hood i).card = 4 := by
  let D := univ.filter fun e => F.incidence e i
  have b : ∀ e ∈ D, ∃ j, i ≠ j ∧ F.incidence e j :=
    fun _ p => F.other (mem_filter.mp p).2
  let f := fun e (p : e ∈ D) => choose (b e p)
  have prop : ∀ e (p : e ∈ D), i ≠ f e p ∧ F.incidence e (f e p) :=
    fun e p => choose_spec (b e p)
  have eq : D.card = (univ.filter (F.adj i)).card := by
    apply card_bij f
    · intro e p
      exact mem_filter.mpr ⟨mem_univ _,(prop e p).1,e,(mem_filter.mp p).2,(prop e p).2⟩
    · intro e p g q he
      apply F.simple
      rw [F.endpoints (prop e p).1 (mem_filter.mp p).2 (prop e p).2,
        F.endpoints (prop g q).1 (mem_filter.mp q).2 (prop g q).2,he]
    · intro j p
      obtain ⟨ne,e,g,h⟩ := (mem_filter.mp p).2
      have u : e ∈ D := mem_filter.mpr ⟨mem_univ _,g⟩
      refine ⟨e,u,?_⟩
      have l : f e u ∈ F.ends e := (prop e u).2
      rw [F.endpoints ne g h,mem_insert,mem_singleton] at l
      exact l.resolve_left (Ne.symm (prop e u).1)
  unfold hood
  rw [card_insert_of_notMem (by simp [adj]),← eq]
  exact congrArg (· + 1) (cu i)

theorem count_hoods (cu : F.cubic) (S : Finset V) (a : F.packing S) :
    (S.biUnion F.hood).card = 4*S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have b : F.packing S := fun i hi j hj => a i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have dj : Disjoint (F.hood x) (S.biUnion F.hood) := by
      apply disjoint_left.mpr
      intro z f g
      obtain ⟨i,h,t⟩ := mem_biUnion.mp g
      exact hx ((a x (mem_insert_self _ _) i (mem_insert_of_mem h) z f t).symm ▸ h)
    rw [biUnion_insert,card_union_of_disjoint dj,F.hood_four cu,ih b,
      card_insert_of_notMem hx,Nat.mul_add,Nat.mul_one,add_comm]

theorem perfect_code (cu : F.cubic) : F.code ↔ Fintype.card V ≤ 4 * F.rho := by
  constructor
  · rintro ⟨S,h,c⟩
    have l : S.card ≤ F.rho := le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have e := F.count_hoods cu S h
    rw [c,card_univ] at e
    omega
  · intro c
    obtain ⟨S,h,b⟩ := F.max_pack
    have l := F.count_hoods cu S h
    have := card_le_univ (S.biUnion F.hood)
    exact ⟨S,h,eq_univ_of_card _ (by omega)⟩

theorem reduction (cu : F.cubic) (hk : 1 ≤ k) :
    beta (PrivatePath.graph F.incidence (k-1)) k ≤
      (k-1)*Fintype.card E + (3*Fintype.card V)/4 ↔ F.code := by
  have u := PrivatePath.identity F.incidence 1 (k-1)
  rw [show 1+(k-1)=k by omega,F.subdivision] at u
  rw [u,F.perfect_code cu]
  omega

theorem nondivisible (cu : F.cubic) (nd : ¬ 4 ∣ Fintype.card V) : ¬ F.code := by
  rintro ⟨S,h,u⟩
  have c := F.count_hoods cu S h
  rw [u,card_univ] at c
  exact nd ⟨_,c⟩
end SimpleInput

def NoFour (G : Graph L R) :=
  ∀ ⦃i u j b⦄, G i j → G i b → G u j → G u b → i = u ∨ j = b
def Subcubic (G : Graph L R) :=
  (∀ i, (univ.filter (G i)).card ≤ 3) ∧
  (∀ j, (univ.filter (fun i => G i j)).card ≤ 3)

/-- Two disjoint edges with no edges between them, in the ordinary complement. -/
def TwoEdges (G : Graph L R) :=
  ∃ a b c d, Colors.adj G a b ∧ Colors.adj G c d ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    ¬ Colors.adj G a c ∧ ¬ Colors.adj G a d ∧
    ¬ Colors.adj G b c ∧ ¬ Colors.adj G b d

omit [Fintype L] [Fintype R] in
theorem NoFour.complement (g : NoFour G) : ¬ TwoEdges G := by
  rintro ⟨a|a,b|b,c|c,d|d,h,j,n,m,p,q,u,w,x,y⟩ <;> simp [Colors.adj] at *
  all_goals first
    | contradiction
    | exact (g u w x y).elim h j
    | exact (g u x w y).elim j h

omit [Fintype L] [Fintype R] in
theorem NoFour.attach (g : NoFour G) (d : ℕ) : NoFour (PrivatePath.graph G d) := by
  rintro ⟨i,r⟩ ⟨u,t⟩ (j|⟨z,b⟩) (l|⟨w,c⟩) a h e f <;>
    simp only [PrivatePath.graph,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at *
  · exact (g a.2 h.2 e.2 f.2).imp_left fun p => ⟨p,a.1.trans e.1.symm⟩
  · exact .inl ⟨h.1.trans f.1.symm,a.1.trans e.1.symm⟩
  · exact .inl ⟨a.1.trans e.1.symm,h.1.trans f.1.symm⟩
  · by_cases k : r = t
    · exact .inl ⟨a.1.trans e.1.symm,k⟩
    exact .inr ⟨a.1.symm.trans h.1,Fin.ext (by omega)⟩

namespace SimpleInput
variable {E V : Type} [Fintype E] [Fintype V] (F : SimpleInput E V)
omit [Fintype E] [Fintype V] in
theorem no_four (d : ℕ) : NoFour (PrivatePath.graph F.incidence d) := by
  apply NoFour.attach
  intro e g i j a b h t
  by_cases ne : i = j
  · exact .inr ne
  exact .inl (F.simple ((F.endpoints ne a b).trans (F.endpoints ne h t).symm))

theorem degree (cu : F.cubic) (d : ℕ) : Subcubic (PrivatePath.graph F.incidence d) := by
  let H := PrivatePath.graph F.incidence d
  constructor
  · rintro ⟨e,i⟩
    let X := univ.filter (H (e,i))
    have l : lefts X ⊆ F.ends e := fun j h => (mem_filter.mp (in_lefts.mp h)).2.2
    have ic (p : E × Fin d) (a : p ∈ rights X) :
        e = p.1 ∧ (i.val = p.2.val ∨ i.val = p.2.val+1) :=
      (mem_filter.mp (in_rights.mp a)).2
    change X.card ≤ 3
    rw [split_card]
    by_cases z : i = 0
    · have b : (rights X).card ≤ 1 := by
        apply card_le_one.mpr
        intro p a q b
        have h := ic p a
        have g := ic q b
        have : i.val = 0 := by rw [z,Fin.val_zero]
        exact Prod.ext (h.1.symm.trans g.1) (Fin.ext (by omega))
      have := card_le_card l
      rw [F.two] at this
      omega
    · have a : lefts X = ∅ := eq_empty_of_forall_notMem fun j h =>
        z (mem_filter.mp (in_lefts.mp h)).2.1
      have c : (rights X).card ≤ ({i.val,i.val-1} : Finset ℕ).card := by
        apply card_le_card_of_injOn (fun p => p.2.val)
        · intro p h
          have b := ic p h
          simp only [mem_coe,mem_insert,mem_singleton]; omega
        · intro p h q b eq
          exact Prod.ext ((ic p h).1.symm.trans (ic q b).1) (Fin.ext eq)
      rw [a,card_empty]
      have := card_le_two (a := i.val) (b := i.val-1)
      omega
  · rintro (j|⟨e,b⟩)
    · apply le_trans _ (cu j).le
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨x,i⟩ p
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2.2⟩
      · rintro ⟨x,i⟩ p ⟨y,z⟩ q eq
        exact Prod.ext eq ((mem_filter.mp p).2.1.trans (mem_filter.mp q).2.1.symm)
    · let l : Fin (d+1) := ⟨b.val,by omega⟩
      let r : Fin (d+1) := ⟨b.val+1,by omega⟩
      apply le_trans _ (show ({(e,l),(e,r)} : Finset (E × Fin (d+1))).card ≤ 3 from
        card_le_two.trans (by omega))
      apply card_le_card
      rintro ⟨x,i⟩ p
      obtain ⟨rfl,h⟩ := (show x = e ∧ (i.val = b.val ∨ i.val = b.val+1)
        from (mem_filter.mp p).2)
      simp only [mem_insert,mem_singleton,Prod.mk.injEq,true_and]
      exact h.imp Fin.ext Fin.ext

theorem supplied (cu : F.cubic) :
    let G := PrivatePath.graph F.incidence 1
    let b := Fintype.card E + 3*Fintype.card V/4
    Subcubic G ∧ ¬ TwoEdges G ∧
      (Colors.total (PrivatePath.Row E 1) (PrivatePath.Col E V 1) - b ≤ Colors.chiB G ↔ F.code) := by
  intro H b
  refine ⟨F.degree cu 1,(F.no_four 1).complement,?_⟩
  have t := F.reduction cu (k := 2) (by omega)
  simp only [Nat.reduceSub,one_mul] at t
  rw [Colors.b_chromatic,← t]
  have l : b ≤ Colors.total (PrivatePath.Row E 1) (PrivatePath.Col E V 1) := by
    simp [b,Colors.total,PrivatePath.Row,PrivatePath.Col]
    omega
  have l' : beta H 2 ≤ Colors.total (PrivatePath.Row E 1) (PrivatePath.Col E V 1) := by
    obtain ⟨M,v,c⟩ := minimum H 2
    have := v.1.fr
    unfold Colors.total
    omega
  change _ ↔ beta H 2 ≤ b
  omega
end SimpleInput
end Matching
