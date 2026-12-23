module
public import Radius

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


theorem exposedDegree (has : HasPM G X) (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (d : x ≠ y)
    (low : Score G X M h) : (nb (Hgraph G X) x).card ≤ 2*(h+1) := by
  have eq (v : V) : X \ {x,v} = (X.erase x).erase v := by ext; simp; tauto
  rw [eq] at m
  apply (card_le_card _).trans (exposureLemma m (mem_erase.mpr ⟨d.symm,j⟩) h)
  intro v t
  have a := memNb.mp t
  obtain ⟨g,F,f,u⟩ := mem_filter.mp a.2
  have ag := (adjInside.mp (show adj (inside G X) x v from ⟨a.1,g⟩)).1
  have vv := (insideIff.mp f.toMatch).2 (memV.mpr ⟨_,u,show v ∈ ({x,v} : Finset V) by simp⟩)
  have q := (dropMate f u (mem_insert_self _ _) (by simp) a.1.symm (pmEssential has i)).2
  have k := (dIff has i (mem_filter.mp q).1).mp q
  rw [eq] at k
  refine mem_filter.mpr ⟨(mem_filter.mp q).1,k,?_⟩
  intro N p
  rw [← eq] at p
  exact (card_le_card (inter_subset_inter (subset_insert {x,v} N) (Subset.refl _))).trans
    (low _ (pmInsert ag i vv p))

theorem interfaceSize (has : HasPM G X) (m : PM G (X \ {x,y}) M) (s : S ⊆ X)
    (i : x ∈ S) (j : y ∉ S) (t : Tight G X S) (cl : boundary M S = ∅)
    (low : Score G X M h) : (endsOn (Hgraph G X) S).card ≤ 2*(h+1) := by
  have a := witnessInterior m s j cl
  apply (card_le_card _).trans (exposureLemma a i h)
  intro v w
  obtain ⟨b,vs⟩ := mem_inter.mp w
  obtain ⟨e,u,k⟩ := memV.mp b
  obtain ⟨l,c⟩ := mem_filter.mp u
  obtain ⟨F,f,o⟩ := (mem_filter.mp l).2
  have p := maxPM f has
  have eq : S \ e = S.erase v := by
    ext z
    have r := card_le_one.mp (show (e ∩ S).card = 1 from c).le v (mem_inter.mpr ⟨k,vs⟩)
    simp only [mem_sdiff,mem_erase]
    constructor
    · exact fun h => ⟨fun d => h.2 (d.symm ▸ k),h.1⟩
    exact fun h => ⟨h.2,fun a => h.1 (r z (mem_inter.mpr ⟨a,h.2⟩)).symm⟩
  have g := interiorVerts t p s o c
  rw [eq] at g
  refine mem_filter.mpr ⟨vs,⟨_,p.1.part (filter_subset _ _),g⟩,?_⟩
  intro N n
  rw [← eq] at n
  have q := replaceInterior t s p o c n
  exact (card_le_card (inter_subset_inter subset_union_right (filter_subset _ _))).trans
    (low _ q)

theorem interfaceProduct (simple : Simple G) (l : U.card ≤ 2*(h+1)) (r : T.card ≤ 2*(h+1))
    (touch : ∀ e ∈ boundary G S, ∃ a ∈ U, ∃ b ∈ T, a ∈ e ∧ b ∈ e ∧ a ≠ b) :
    (boundary G S).card ≤ 2*(h+1)*(2*(h+1)) := by
  have sub : boundary G S ⊆ (U ×ˢ T).image (fun p => ({p.1,p.2} : Finset V)) := by
    intro e i
    obtain ⟨a,j,b,k,p,q,d⟩ := touch e i
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨j,k⟩,
      eq_of_subset_of_card_le (by simp [insert_subset_iff,p,q])
        (by change e.card ≤ ({a,b} : Finset V).card
            rw [simple _ (mem_filter.mp i).1,card_pair d])⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul l r

theorem splitWidth (has : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (d : x ≠ y)
    (split : Split G M X S) (low : Score G X M h) :
    (boundary (Hgraph G X) S).card ≤ 2*(h+1)*(2*(h+1)) := by
  obtain ⟨s,o,_,_,t,cl⟩ := split
  have q := (pairCross d).mp (splitSeparates m i j d s o cl)
  have z : PM G (X \ {y,x}) M := by rw [pair_comm]; exact m
  have sm (F : Edges V) (p : Match G F) : Simple F := p.two
  have a : (endsOn (Hgraph G X) S).card ≤ 2*(h+1) := by
    rcases q with ⟨u,v⟩|⟨u,v⟩
    · exact interfaceSize has m s u v t cl low
    exact interfaceSize has z s u v t cl low
  have r : Tight G X (X \ S) := by
    intro F p
    rw [complementBoundary (sm _ p.1) p.2.subset,t F p]
  have b := complementBoundary (sm _ m.1) (m.2.subset.trans sdiff_subset) S
  rw [cl] at b
  have f : (endsOn (Hgraph G X) (X \ S)).card ≤ 2*(h+1) := by
    rcases q with ⟨u,v⟩|⟨u,v⟩
    · exact interfaceSize has z sdiff_subset (mem_sdiff.mpr ⟨j,v⟩)
        (fun h => (mem_sdiff.mp h).2 u) r b low
    exact interfaceSize has m sdiff_subset (mem_sdiff.mpr ⟨i,v⟩)
      (fun h => (mem_sdiff.mp h).2 u) r b low
  have simple : Simple (Hgraph G X) := by
    intro e p
    obtain ⟨F,h,l⟩ := (mem_filter.mp p).2
    exact h.two _ l
  have v : verts (Hgraph G X) ⊆ X := by
    intro w u
    obtain ⟨e,p,k⟩ := memV.mp u
    exact (mem_filter.mp (mem_filter.mp p).1).2 k
  unfold endsOn at f
  rw [complementBoundary simple v] at f
  apply interfaceProduct simple a f
  intro e h
  obtain ⟨p,c⟩ := mem_filter.mp h
  obtain ⟨u,l⟩ := card_pos.mp (by rw [show (e ∩ S).card = 1 from c]; decide : 0 < (e ∩ S).card)
  obtain ⟨g,r⟩ := mem_inter.mp l
  obtain ⟨w,k,n⟩ := exists_mem_ne (by rw [simple _ p]; decide : 1 < e.card) u
  have wv := v (memV.mpr ⟨_,p,k⟩)
  have d' : w ∉ S := fun i => n (card_le_one.mp (show (e ∩ S).card = 1 from c).le _ (mem_inter.mpr ⟨k,i⟩) _ l)
  exact ⟨u,mem_inter.mpr ⟨memV.mpr ⟨_,h,g⟩,r⟩,
    w,mem_inter.mpr ⟨memV.mpr ⟨_,h,k⟩,mem_sdiff.mpr ⟨wv,d'⟩⟩,g,k,n.symm⟩

end C3
