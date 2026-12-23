module
public import TightChain

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


theorem pmInsert (a : adj G x y) (i : x ∈ X) (j : y ∈ X)
    (p : PM G (X \ {x,y}) M) : PM G X (insert {x,y} M) := by
  obtain ⟨f,_,e⟩ := plusEdge p.1 a (by simp [p.2]) (by simp [p.2])
  rw [p.2,show insert x (insert y (X \ {x,y})) = X by ext; simp; grind] at e
  exact ⟨f,e⟩

theorem elementaryAllowed (p : Elementary G X) (i : x ∈ X) (j : y ∈ X) (a : adj G x y) :
    adj (Hgraph G X) x y ↔ y ∉ rows G X x := by
  constructor
  · intro l h
    have q := allowedRow p.1 i (mem_insert_self _ _) l
    exact (mem_sdiff.mp ((mem_insert.mp h).resolve_left a.1.symm)).2 q
  intro h
  have z : ¬incompatible G X x y := mt (onComponent p.1 p.2 (Subset.refl _) i j).mp h
  obtain ⟨M,m⟩ := (show HasPM G (X \ {x,y}) from by_contra fun w => z (.inr w))
  have q := pmMax (pmInsert a i j m)
  exact ⟨a.1,mem_filter.mpr ⟨q.sub (mem_insert_self _ _),_,q,mem_insert_self _ _⟩⟩

theorem elementaryContact (p : Elementary G X) (i : x ∈ X)
    (u : y ∈ rows G X x) (v : z ∈ X \ rows G X x) (a : adj G y z) :
    adj (Hgraph G X) y z := by
  obtain ⟨zv,ne⟩ := mem_sdiff.mp v
  have yv := (rowBarrier p.1 i).1 u
  apply (elementaryAllowed p yv zv a).mpr
  intro h
  have l := incompatibleTrans p.1 p.2 (Subset.refl _) i yv zv
    ((onComponent p.1 p.2 (Subset.refl _) i yv).mpr u)
    ((onComponent p.1 p.2 (Subset.refl _) yv zv).mpr h)
  exact ne ((onComponent p.1 p.2 (Subset.refl _) i zv).mp l)

theorem scoreIff : ScoreOne G X A ↔ ∀ F, PM G X F → (F ∩ A).card ≤ 1 := by
  constructor
  · intro h F f
    exact card_le_one.mpr fun _ i _ j => h _ (mem_inter.mp i).2 _ (mem_inter.mp j).2
      ⟨_,f,(mem_inter.mp i).1,(mem_inter.mp j).1⟩
  rintro h e i f j ⟨M,m,t,u⟩
  exact card_le_one.mp (h M m) e (mem_inter.mpr ⟨t,i⟩) f (mem_inter.mpr ⟨u,j⟩)

theorem degreeFour (has : HasPM G X) (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (d : x ≠ y)
    (low : ScoreOne G X M) : (nb (Hgraph G X) x).card ≤ 4 := by
  have eq (v : V) : X \ {x,v} = (X.erase x).erase v := by ext; simp; tauto
  rw [eq] at m
  apply (card_le_card _).trans (exposureLemma m (mem_erase.mpr ⟨d.symm,j⟩) 1)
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
    (scoreIff.mp low _ (pmInsert ag i vv p))

def endsOn (G : Edges V) (S : Finset V) := verts (boundary G S) ∩ S

theorem witnessInterior (m : PM G (X \ {x,y}) M) (s : S ⊆ X) (l : y ∉ S)
    (h : boundary M S = ∅) : PM G (S.erase x) (inside M S) := by
  refine ⟨m.1.part (filter_subset _ _),?_⟩
  ext t
  constructor
  · intro j
    obtain ⟨e,p,q⟩ := memV.mp j
    obtain ⟨u,v⟩ := mem_filter.mp p
    have w := (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,u,q⟩))).2
    exact mem_erase.mpr ⟨fun n => w (by simp [n]),v q⟩
  intro j
  obtain ⟨r,u⟩ := mem_erase.mp j
  have b : t ∈ verts M := by
    rw [m.2]
    exact mem_sdiff.mpr ⟨s u,by simp [r,show t ≠ y from fun n => l (n ▸ u)]⟩
  obtain ⟨e,p,q⟩ := memV.mp b
  exact memV.mpr ⟨_,mem_filter.mpr ⟨p,(crossOrInside (m.1.two _ p) q u).resolve_right
    (fun k => (eq_empty_iff_forall_notMem.mp h e) (mem_filter.mpr ⟨p,k⟩))⟩,q⟩

theorem replaceInterior (t : Tight G X S) (s : S ⊆ X) (p : PM G X F)
    (a : e ∈ F) (c : crosses S e) (q : PM G (S \ e) M) :
    PM G X ((F \ inside F S) ∪ M) := by
  have r : inside F S ⊆ F := filter_subset _ _
  have v := complementVerts p.1 r
  rw [p.2,interiorVerts t p s a c] at v
  exact ⟨(p.1.part sdiff_subset).merge q.1
    (by rw [v,q.2]; exact sdiff_disjoint),by
      rw [joinVerts,v,q.2,sdiff_union_of_subset (sdiff_subset.trans s)]⟩

theorem interfaceFour (has : HasPM G X) (m : PM G (X \ {x,y}) M) (s : S ⊆ X)
    (i : x ∈ S) (j : y ∉ S) (t : Tight G X S) (cl : boundary M S = ∅)
    (low : ScoreOne G X M) : (endsOn (Hgraph G X) S).card ≤ 4 := by
  have a := witnessInterior m s j cl
  apply (card_le_card _).trans (exposureLemma a i 1)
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
    (scoreIff.mp low _ q)

theorem complementBoundary (c : Simple G) (v : verts G ⊆ X) (S : Finset V) :
    boundary G (X \ S) = boundary G S := by
  ext e
  simp only [boundary,mem_filter,crosses]
  by_cases h : e ∈ G
  · have sub : e ⊆ X := fun _ i => v (memV.mpr ⟨_,h,i⟩)
    have eq : e ∩ (X \ S) = e \ S := by ext; simp; grind
    have t := card_sdiff_add_card_inter e S
    rw [c e h] at t
    rw [eq,and_iff_right h,and_iff_right h]
    omega
  simp [h]

theorem splitSixteen (has : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (d : x ≠ y)
    (split : Split G M X S) (low : ScoreOne G X M) :
    (boundary (Hgraph G X) S).card ≤ 16 := by
  obtain ⟨s,o,_,_,t,cl⟩ := split
  have q := (pairCross d).mp (splitSeparates m i j d s o cl)
  have z : PM G (X \ {y,x}) M := by rw [pair_comm]; exact m
  have sm (F : Edges V) (p : Match G F) : Simple F := p.two
  have a : (endsOn (Hgraph G X) S).card ≤ 4 := by
    rcases q with ⟨u,v⟩|⟨u,v⟩
    · exact interfaceFour has m s u v t cl low
    exact interfaceFour has z s u v t cl low
  have r : Tight G X (X \ S) := by
    intro F p
    rw [complementBoundary (sm _ p.1) p.2.subset,t F p]
  have b := complementBoundary (sm _ m.1) (m.2.subset.trans sdiff_subset) S
  rw [cl] at b
  have f : (endsOn (Hgraph G X) (X \ S)).card ≤ 4 := by
    rcases q with ⟨u,v⟩|⟨u,v⟩
    · exact interfaceFour has z sdiff_subset (mem_sdiff.mpr ⟨j,v⟩)
        (fun h => (mem_sdiff.mp h).2 u) r b low
    exact interfaceFour has m sdiff_subset (mem_sdiff.mpr ⟨i,v⟩)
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
  apply interfaceBound simple a f
  intro e h
  obtain ⟨p,c⟩ := mem_filter.mp h
  obtain ⟨u,l⟩ := card_pos.mp (by rw [show (e ∩ S).card = 1 from c]; decide : 0 < (e ∩ S).card)
  obtain ⟨g,r⟩ := mem_inter.mp l
  obtain ⟨w,k,n⟩ := exists_mem_ne (by rw [simple _ p]; decide : 1 < e.card) u
  have wv := v (memV.mpr ⟨_,p,k⟩)
  have d' : w ∉ S := fun i => n (card_le_one.mp (show (e ∩ S).card = 1 from c).le _ (mem_inter.mpr ⟨k,i⟩) _ l)
  exact ⟨u,mem_inter.mpr ⟨memV.mpr ⟨_,h,g⟩,r⟩,
    w,mem_inter.mpr ⟨memV.mpr ⟨_,h,k⟩,mem_sdiff.mpr ⟨wv,d'⟩⟩,g,k,n.symm⟩

end General
