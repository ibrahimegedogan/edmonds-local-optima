module
public import ShortChanges

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

theorem pairDistinct (m : Match G M) (i : {x,y} ∈ M) : x ≠ y := by
  intro e
  have := m.two _ i
  simp [e] at this

theorem patchThree {c d : V} (i : x ∈ X) (j : y ∈ X) (m : PM G (X \ {x,y}) M)
    (t : Resistant G X M) (xy : x ≠ y) (l : {a,b} ∈ M) (r : {c,d} ∈ M)
    (n : ({a,b} : Finset V) ≠ {c,d}) (p : adj G x a) (q : adj G b c) (w : adj G d y) : False := by
  have away (e) (k : e ∈ M) : Disjoint e {x,y} :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,k,h⟩))).2
  have e := away _ l
  have f := away _ r
  have z := edgeDist m.1 l r n
  have ab := pairDistinct m.1 l
  have cd := pairDistinct m.1 r
  simp at e f z
  apply noPatch (A := {{a,b},{c,d}}) (by simp [insert_subset_iff,i,j]) m t
    (by simp [insert_subset_iff,l,r]) (card_pair n).le
  rw [show verts ({{a,b},{c,d}} : Edges V) = ({a,b} : Finset V) ∪ {c,d} by simp [verts]]
  have eq : (({x,y} : Finset V) ∪ ({a,b} ∪ {c,d})) \ {x,a} = {b,c,d,y} := by
    ext u
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton]
    grind
  have eq' : ({b,c,d,y} : Finset V) \ {b,c} = {d,y} := by
    ext u
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  refine ⟨_,pmInsert (M := insert {b,c} (insert {d,y} ∅)) p (by simp) (by simp) ?_⟩
  rw [eq]
  apply pmInsert q (by simp) (by simp)
  rw [eq']
  exact pmInsert w (by simp) (by simp) (by simp [PM,blank,verts])

theorem pmReverse (h : PM G (X \ {x,y}) M) : PM G (X \ {y,x}) M := by
  rw [pair_comm]; exact h

theorem mateExists (m : Match G M) (i : x ∈ verts M) : ∃ y, {x,y} ∈ M := by
  obtain ⟨e,j,t⟩ := memV.mp i
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (m.two _ j)
  rcases mem_insert.mp t with rfl|h
  · exact ⟨_,j⟩
  rw [mem_singleton.mp h]
  exact ⟨a,by rwa [pair_comm]⟩

theorem mateSym (p : {x,y} ∈ M) : {y,x} ∈ M := by rw [pair_comm]; exact p

theorem mateEq (m : Match G M) (i : {x,y} ∈ M) (j : {x,z} ∈ M) : y = z := by
  have e := m.uniq i j (mem_insert_self _ _) (mem_insert_self _ _)
  have s : y ∈ ({x,z} : Finset V) := e ▸ (by simp : y ∈ ({x,y} : Finset V))
  exact mem_singleton.mp ((mem_insert.mp s).resolve_left (Ne.symm (pairDistinct m i)))

theorem mateMany {D : Finset V} (m : Match G M) (s : D ⊆ verts M) :
    ∃ P : Finset V, P.card = D.card ∧ ∀ a ∈ P, ∃ b ∈ D, {a,b} ∈ M := by
  choose! f w using fun x (i : x ∈ D) => mateExists m (s i)
  refine ⟨D.image f,card_image_iff.mpr ?_,?_⟩
  · intro x i y j e
    exact mateEq m (mateSym (w _ i)) (by rw [e]; exact mateSym (w _ j))
  intro a t
  obtain ⟨b,i,rfl⟩ := mem_image.mp t
  exact ⟨b,i,mateSym (w _ i)⟩

end C3
