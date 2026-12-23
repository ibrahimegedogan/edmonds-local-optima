module
public import Mimicking

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Grid

open Site
variable {m k : ℕ} {p : 0 < k} {A B U : Finset (Fin m)}

/-- A request can use any union of whole consecutive arm pairs. -/
def Paired (U : Finset (Fin m)) :=
  ∀ i ∈ U, ∃ j ∈ U, (i.val % 2 = 0 ∧ i.val+1 = j.val) ∨
    (j.val % 2 = 0 ∧ j.val+1 = i.val)

def available (U : Finset (Fin m)) (i : Fin m) (h : Fin (2*k)) :=
  i ∈ U → h.val+1 < 2*k

def sends (U : Finset (Fin m)) (i : Fin m) (h : Fin (2*k)) :=
  h.val % 2 = (if i ∈ U then 1 else 0) ∨
  (i ∈ U ∧ h.val = 0 ∧ i.val % 2 = 0)

def send (U : Finset (Fin m)) (i : Fin m) (h : Fin (2*k)) (j : Fin m) (g : Fin (2*k)) :=
  (i = j ∧ h.val+1 = g.val ∧ h.val % 2 = (if i ∈ U then 1 else 0)) ∨
  (i ∈ U ∧ j ∈ U ∧ h.val = 0 ∧ g.val = 0 ∧ i.val % 2 = 0 ∧ i.val+1 = j.val)

theorem sendSpec {i j : Fin m} {h g : Fin (2*k)} (t : send U i h j g) :
    sends U i h ∧ ¬ sends U j g ∧ available U i h ∧ available U j g := by
  rcases t with ⟨rfl,l,s⟩|⟨u,v,l,r,s,t⟩
  · by_cases u : i ∈ U <;> simp [sends,available,u] at * <;> omega
  simp [sends,available,u,v,l,r,s]
  omega

theorem sent {i : Fin m} {h : Fin (2*k)} (paired : Paired U)
    (l : available U i h) (f : sends U i h) :
    ∃ j g, send U i h j g := by
  rcases f with t|⟨u,z,e⟩
  · have b : h.val+1 < 2*k := by
      by_cases a : i ∈ U
      · exact l a
      rw [ite_eq_right a] at t
      omega
    exact ⟨i,⟨_,b⟩,Or.inl ⟨rfl,rfl,t⟩⟩
  obtain ⟨j,v,q⟩ := paired i u
  exact ⟨j,h,Or.inr ⟨u,v,z,z,e,by omega⟩⟩

theorem received {i : Fin m} {h : Fin (2*k)} (paired : Paired U)
    (f : ¬ sends U i h) : ∃ j g, send U j g i h := by
  by_cases z : h.val = 0
  · have t : i ∈ U := by by_contra no; exact f (Or.inl (by simp [z,no]))
    have e : i.val % 2 ≠ 0 := fun v => f (Or.inr ⟨t,z,v⟩)
    obtain ⟨j,u,d⟩ := paired i t
    exact ⟨j,h,Or.inr ⟨u,t,z,z,d.resolve_left (fun l => e l.1)⟩⟩
  let g : Fin (2*k) := ⟨h.val-1,by omega⟩
  have t := not_or.mp f
  refine ⟨i,g,Or.inl ⟨rfl,by dsimp [g]; omega,?_⟩⟩
  have e := t.1
  dsimp [g]
  split_ifs at e ⊢ <;> omega

def selection (A B : Finset (Fin m)) (s : Bool) := if s then B else A

def armChoice (A B : Finset (Fin m)) : Reln (Site m k) := fun a b =>
  ∃ s i h j g, a = arm s i h ∧ b = arm s j g ∧ send (selection A B s) i h j g

def reserve (p : 0 < k) (A B : Finset (Fin m)) := arms m k \ target p A B

theorem reserved {s i h} : arm s i h ∈ reserve p A B ↔ available (selection A B s) i h := by
  simp only [reserve,Set.mem_sdiff,targetArm,available,selection]
  exact ⟨fun t l => by have ne : h.val ≠ 2*k-1 := fun e => t.2 ⟨e,l⟩; omega,fun l =>
    ⟨⟨_,_,_,rfl⟩,fun q => by have := l q.2; omega⟩⟩

theorem armChoices (p : 0 < k) (u : Paired A) (v : Paired B) :
    ∃ M, PM (ambient m p) (reserve p A B) M := by
  let f : Site m k → Prop
    | arm s i h => sends (selection A B s) i h
    | _ => False
  have paired (s) : Paired (selection A B s) := by cases s; exact u; exact v
  apply orient f (armChoice A B)
  · rintro _ _ ⟨s,i,h,j,g,rfl,rfl,t⟩
    obtain ⟨l,r,a,b⟩ := sendSpec t
    refine ⟨?_,l,r,reserved.mpr a,reserved.mpr b⟩
    rcases t with ⟨rfl,t,_⟩|⟨_,_,z,w,l,e⟩
    · exact frameEdge (.step t)
    have : h = g := by omega
    subst g
    exact frameEdge (.pair z l e)
  · rintro _ ⟨⟨s,i,h,rfl⟩,a⟩ l
    obtain ⟨j,g,t⟩ := sent (paired s) (reserved.mp ⟨⟨s,i,h,rfl⟩,a⟩) l
    refine ⟨_,⟨_,_,_,_,_,rfl,rfl,t⟩,?_⟩
    rintro _ ⟨o,x,d,y,w,e,rfl,z⟩
    cases e
    unfold send at z t
    split_ifs at z t <;> congr 1 <;> grind
  rintro _ ⟨⟨s,i,h,rfl⟩,_⟩ l
  obtain ⟨j,g,t⟩ := received (i := i) (h := h) (paired s) l
  refine ⟨_,⟨_,_,_,_,_,rfl,rfl,t⟩,?_⟩
  rintro _ ⟨o,x,d,y,w,rfl,e,z⟩
  cases e
  unfold send at z t
  split_ifs at z t <;> congr 1 <;> grind

theorem accessible (p : 0 < k) (u : Paired A) (v : Paired B) :
    ∃ M, PM (ambient m p) (reserve p A B) M ∧
      ((∃ N, PM (ambient m p) (target p A B) N ∧
        PM (ambient m p) (C (ambient m p) (base 3)) (join M N)) ↔ A.card = B.card) := by
  obtain ⟨M,t⟩ := armChoices p u v
  refine ⟨M,t,fun ⟨_,h,_⟩ => (embeddedSignature p A B).mp ⟨_,h⟩,fun eq => ?_⟩
  obtain ⟨N,n⟩ := (embeddedSignature p A B).mpr eq
  have sub : target p A B ⊆ arms m k ∪ K m k := by
    rintro i ((h|h)|h)
    · exact Or.inr h
    all_goals
      obtain ⟨_,_,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨_,_,_,rfl⟩
  have e : reserve p A B ∪ target p A B = C (ambient m p) (base 3) := by
    rw [Cbase]
    ext i
    have s := @sub i
    simp only [reserve,Set.mem_sdiff,Set.mem_union,target] at s ⊢
    tauto
  refine ⟨N,n,?_⟩
  rw [← e]
  exact t.combine n (Set.disjoint_left.mpr fun _ h r => h.2 r)

/-- Every even count up to the side length can actually be requested. -/
theorem prefixPairs (m q : ℕ) (le : 2*q ≤ m) :
    ∃ U : Finset (Fin m), Paired U ∧ U.card = 2*q := by
  let U := univ.filter (fun i : Fin m => i.val < 2*q)
  have mem (i : Fin m) : i ∈ U ↔ i.val < 2*q := by simp [U]
  refine ⟨U,?_,?_⟩
  · intro i hi
    have h := (mem i).mp hi
    by_cases t : i.val % 2 = 0
    · let j : Fin m := ⟨i.val+1,by omega⟩
      exact ⟨j,(mem _).mpr (by dsimp [j]; omega),Or.inl ⟨t,rfl⟩⟩
    let j : Fin m := ⟨i.val-1,by omega⟩
    exact ⟨j,(mem _).mpr (by dsimp [j]; omega),Or.inr (by dsimp [j]; omega)⟩
  rw [← card_range (2*q)]
  apply card_bij (fun i _ => i.val)
  · exact fun i h => mem_range.mpr ((mem i).mp h)
  · exact fun _ _ _ _ e => Fin.ext e
  intro n hn
  have l := mem_range.mp hn
  exact ⟨⟨n,l.trans_le le⟩,(mem _).mpr l,rfl⟩

theorem splitOrder (m k : ℕ) : (K m k).toFinset.card = 4*m*m := by
  let P := Bool × Fin (2*m) × Fin m
  let f : P → Site m k := fun t => cell t.1 t.2.1 t.2.2
  have eq : (K m k).toFinset = univ.image f := by
    ext i
    rw [Set.mem_toFinset,mem_image]
    constructor
    · rintro ⟨o,r,c,rfl⟩
      exact ⟨(o,r,c),mem_univ _,rfl⟩
    rintro ⟨⟨o,r,c⟩,_,rfl⟩
    exact ⟨o,r,c,rfl⟩
  rw [eq,card_image_of_injective _ (by rintro ⟨o,r,c⟩ ⟨u,x,y⟩ h; change cell o r c = (cell u x y : Site m k) at h; cases h; rfl),card_univ]
  simp [P,← Nat.mul_assoc]

/-- Section 7, with one labeled terminal set shared by the exterior and its replacements. -/
theorem sectionSeven (m k : ℕ) (pos : 0 < m) (p : 0 < k) :
    let G := ambient m p
    let L := pins p false (univ : Finset (Fin m))
    let R := pins p true (univ : Finset (Fin m))
    (∃ M, PM G Set.univ M) ∧
    C G (base 3) \ ball m p = K m k ∧
    (∃ i, piece (components G (ball m p)) i = K m k) ∧
    ports G (ball m p) (K m k) = ↑(L ∪ R) ∧
    (L ∪ R).card = 2*m ∧
    (∀ U ⊆ L ∪ R, (∃ M, PM G (K m k ∪ ↑U) M) ↔ (U ∩ L).card = (U ∩ R).card) ∧
    (∀ {V : Type} [Fintype V] (H : SimpleGraph V) (e : Bool × Fin m ↪ V),
      Mimics p H e → m ≤ 4*(Separator.treewidth H+1)) := by
  intro G L R
  refine ⟨ambientPM _ _,exterior _ _,actualComponent p pos,boundary _ _,?_,?_,?_⟩
  · have t := boundarySize m p
    rw [boundary,Finset.toFinset_coe] at t
    exact t
  · exact fun U sub => subsetTest (balancedPins p (embeddedSignature p)) U sub
  exact fun _ _ h => mimickingBound h

end Blossom.Grid
