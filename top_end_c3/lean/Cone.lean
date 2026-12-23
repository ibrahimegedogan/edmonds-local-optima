module
public import DualMass
public import Embedding

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {pot : V → ℚ} {zt : Finset V → ℚ}

def NearScore (G : Edges V) (X : Finset V) (M : Edges V) (h : ℕ) :=
  ∀ x ∈ X, Score G (X.erase x) M h

theorem apexUpper (d : Dual H (insert a X) L (pmVec M) pot zt)
    (v : tau (insert a X) L pot zt ≤ h) (r : Reduced (insert a X) L a)
    (na : a ∉ X) (fc : FC G X) (gh : G ⊆ H) (big : 1 < X.card) :
    pot a ≤ h := by
  have pm (t) (j : t ∈ X) : HasPM H (insert a X \ {a,t}) := by
    obtain ⟨F,f⟩ := fc.2 t j
    exact ⟨F,f.1.mono gh,by rw [f.2]; ext; simp; grind⟩
  have sub (S) (i : S ∈ L) : S ⊆ X :=
    fun t j => (mem_insert.mp ((d.1 S i).1 j)).resolve_left (fun eq => (r.2 S i).1 (eq ▸ j))
  have ex : ∃ x ∈ X, ∃ y ∈ X, adj G x y ∧ ∀ S ∈ L, x ∈ S → y ∉ S := by
    by_cases eL : L.Nonempty
    · obtain ⟨S,i,hi⟩ := exists_max_image L card eL
      have p := (r.2 S i).2.2
      have ex : ¬ X ⊆ S := by
        intro t
        have u : insert a X \ S ⊆ ({a} : Finset V) := by
          intro u j
          obtain ⟨k,n⟩ := mem_sdiff.mp j
          exact mem_singleton.mpr ((mem_insert.mp k).resolve_right fun q => n (t q))
        have := card_le_card u
        simp at this
        omega
      obtain ⟨x,k,n⟩ := not_subset.mp ex
      obtain ⟨F,f⟩ := fc.2 x k
      have s : S ⊆ X.erase x := fun y j => mem_erase.mpr ⟨fun t => n (t ▸ j),sub S i j⟩
      have odd := oddBoundary f s (d.1 S i).2.1
      obtain ⟨e,q⟩ := card_pos.mp (show 0 < (boundary F S).card by omega)
      obtain ⟨u,l,w,b,hg,_⟩ := crossPairIn f.1.two q
      have wv := f.2.subset (memV.mpr ⟨_,hg.2,show w ∈ ({u,w} : Finset V) by simp⟩)
      refine ⟨_,sub S i l,_,(mem_erase.mp wv).2,⟨hg.1,f.1.sub hg.2⟩,?_⟩
      intro T j t
      rcases r.1 S i T j with c|c|c
      · rw [← eq_of_subset_of_card_le c (hi T j)]; exact b
      · exact fun w => b (c w)
      exact (disjoint_left.mp c l t).elim
    obtain ⟨x,k⟩ := fc.1
    obtain ⟨F,f⟩ := fc.2 x k
    obtain ⟨u,j⟩ := card_pos.mp (show 0 < (X.erase x).card by rw [card_erase_of_mem k]; omega)
    obtain ⟨w,c,i⟩ := matePair f.1 (x := u) (by rw [f.2]; exact j)
    have wv := f.2.subset (memV.mpr ⟨_,i,show w ∈ ({u,w} : Finset V) by simp⟩)
    exact ⟨_,(mem_erase.mp j).2,_,(mem_erase.mp wv).2,⟨c.1,f.1.sub i⟩,fun S i => (eL ⟨S,i⟩).elim⟩
  obtain ⟨x,i,y,j,e,sep⟩ := ex
  have ax : a ≠ x := fun u => na (u.symm ▸ i)
  have ay : a ≠ y := fun u => na (u.symm ▸ j)
  have eq : loadCut L zt {x,y} = loadCut L zt {a,x} + loadCut L zt {a,y} := by
    unfold loadCut
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S k
    simp only [pairCross ax,pairCross ay,pairCross e.1,(r.2 S k).1]
    by_cases xs : x ∈ S
    · simp [xs,sep S k xs]
    simp [xs]
  have a1 := deleteMetric d (mem_insert_self _ _) (mem_insert_of_mem i) ax (pm _ i)
  have a2 := deleteMetric d (mem_insert_self _ _) (mem_insert_of_mem j) ay (pm _ j)
  have e' : adj H x y := ⟨e.1,gh e.2⟩
  linarith [dualEdge d e',(d.2 _ e'.2).1]

theorem apexCharge (d : Dual H (insert a X) L (pmVec M) pot zt)
    (v : tau (insert a X) L pot zt ≤ h) (r : Reduced (insert a X) L a)
    (na : a ∉ X) (m : Match H M) (u : verts M ⊆ X) (pos : 1 ≤ (X \ verts M).card)
    (all : ∀ x ∈ X, adj H a x) (ub : pot a ≤ h) :
    M.card ≤ (X \ verts M).card * h := by
  let T := X \ verts M
  have bound : (∑ S ∈ L, zt S * (1 - (boundary M S).card : ℚ)) ≤
      ∑ x ∈ T, loadCut L zt {a,x} := by
    unfold loadCut
    rw [sum_comm (s := T)]
    apply sum_le_sum
    intro S i
    obtain ⟨s,o,n⟩ := d.1 S i
    have nn (x : V) (_ : x ∈ T) : (0 : ℚ) ≤ if crosses S {a,x} then zt S else 0 := by
      split <;> simp [n]
    by_cases b : (boundary M S).card = 0
    · have e : ¬ S ⊆ verts M := by
        intro t
        have k := shoreCount m S
        rw [inter_eq_right.mpr t] at k
        omega
      obtain ⟨x,j,k⟩ := not_subset.mp e
      have xs : x ∈ X := (mem_insert.mp (s j)).resolve_left fun q => (r.2 S i).1 (q ▸ j)
      have c := (pairCross (all x xs).1).mpr (.inr ⟨j,(r.2 S i).1⟩)
      exact le_trans (by simp [b,c]) (single_le_sum nn (mem_sdiff.mpr ⟨xs,k⟩ : x ∈ T))
    have t : (1 : ℚ) ≤ (boundary M S).card := by exact_mod_cast (by omega : 1 ≤ (boundary M S).card)
    exact (mul_nonpos_of_nonneg_of_nonpos n (sub_nonpos.mpr t)).trans (sum_nonneg nn)
  have loads : (∑ x ∈ T, loadCut L zt {a,x}) ≤ ∑ x ∈ T, (pot a + pot x) := by
    apply sum_le_sum
    intro x i
    have e := all x (mem_sdiff.mp i).1
    linarith [dualEdge d e,(d.2 _ e.2).1]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at loads
  have eq := slackIdentity m L (pmVec M) zt pot
  rw [weightCount,inter_self,tau] at eq
  have nn : 0 ≤ ∑ e ∈ M, slack L (pmVec M) pot zt e :=
    sum_nonneg fun _ i => (d.2 _ (m.sub i)).2
  have flip : (∑ S ∈ L, zt S * (1 - (boundary M S).card : ℚ)) =
      -(∑ S ∈ L, zt S * ((boundary M S).card - (1 : ℚ))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [flip] at bound
  have total : (∑ x ∈ T, pot x) + (∑ x ∈ verts M, pot x) = ∑ x ∈ X, pot x := sum_sdiff u
  rw [tau,sum_insert na] at v
  have p : (1 : ℚ) ≤ T.card := by exact_mod_cast pos
  have q := mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr ub)
  have t : (M.card : ℚ) ≤ T.card * (h : ℚ) := by linarith
  exact_mod_cast t

theorem coneWithLabel (s : Simple G) (v : verts G ⊆ X) (fc : FC G X)
    (na : a ∉ X) (m : Match G M) (low : NearScore G X M h) :
    M.card ≤ (X \ verts M).card * h := by
  have u := (vmono m.sub).trans v
  have cnt := card_le_card u
  rw [m.count] at cnt
  have odd := fcParity fc
  by_cases big : 1 < X.card
  · let H := completed G X {a}
    have sub : G ⊆ H := subset_union_left
    have all : ∀ x ∈ X, adj H a x := fun x i =>
      ⟨fun e => na (e.symm ▸ i),mem_union_right _ (contactMem.mpr ⟨a,by simp,x,i,rfl⟩)⟩
    have edge (e) (i : e ∈ H) : e ∈ G ∨ ∃ x ∈ X, e = {a,x} := by
      rcases mem_union.mp i with p|p
      · exact .inl p
      obtain ⟨d,j,x,k,rfl⟩ := contactMem.mp p
      rw [mem_singleton.mp j]
      exact .inr ⟨_,k,rfl⟩
    have sh : Simple H := by
      intro e i
      rcases edge e i with t|⟨x,j,rfl⟩
      · exact s e t
      exact card_pair (all x j).1
    have vh : verts H ⊆ insert a X := by
      intro t l
      obtain ⟨e,i,j⟩ := memV.mp l
      rcases edge _ i with p|⟨x,k,rfl⟩
      · exact mem_insert_of_mem (v (memV.mpr ⟨_,p,j⟩))
      simp only [mem_insert,mem_singleton] at j
      rcases j with rfl|rfl <;> simp_all only [mem_insert,true_or,or_true]
    obtain ⟨x,i⟩ := fc.1
    obtain ⟨F,f⟩ := fc.2 x i
    have p : HasPM H (insert a X) := by
      have eq : insert a X \ {a,x} = X.erase x := by ext; simp; grind
      exact ⟨_,pmInsert (all x i) (mem_insert_self _ _) (mem_insert_of_mem i)
        ⟨f.1.mono sub,f.2.trans eq.symm⟩⟩
    have ok : Score H (insert a X) M h := by
      intro N n
      have ds : Disjoint ({a} : Finset V) X := by simp [na]
      obtain ⟨j,k⟩ := dummyRestrict v ds n.1 (by rw [n.2]; simp)
      have r := n.1.count
      rw [n.2,card_insert_of_notMem na] at r
      rw [card_singleton] at k
      have t := (vmono j.sub).trans v
      have sz : (X \ verts (N ∩ G)).card = 1 := by
        rw [card_sdiff_of_subset t,j.count]; omega
      obtain ⟨y,d⟩ := card_eq_one.mp sz
      have yv := (mem_sdiff.mp (show y ∈ X \ verts (N ∩ G) by rw [d]; simp)).1
      have eq : verts (N ∩ G) = X.erase y := by rw [← insideDel,← d]; ext; simp; grind
      have r' := low y yv _ ⟨j,eq⟩
      rwa [inter_assoc,inter_eq_right.mpr m.sub] at r'
    obtain ⟨_,_,_,_,_,r,d,_,ub,_⟩ := optimalLaminar sh vh p (mem_insert_self _ _) ok
    exact apexCharge d ub r na (m.mono sub) u
      (by rw [card_sdiff_of_subset u,m.count]; omega) all (apexUpper d ub r na fc sub big)
  omega

theorem coneInjective {Y : Type} {ι : V → Y} (inj : Function.Injective ι)
    (a : Y) (fresh : a ∉ X.image ι) (s : Simple G) (fc : FC G X) (m : Match G M)
    (u : verts M ⊆ X) (low : NearScore G X M h) :
    M.card ≤ (X \ verts M).card * h ∧ X.card ≤ (X \ verts M).card * (2*h+1) := by
  let J := inside G X
  have fc' : FC J X := by
    refine ⟨fc.1,fun t i => ?_⟩
    obtain ⟨F,f⟩ := fc.2 t i
    exact ⟨_,insideIff.mpr ⟨f.1,f.2.subset.trans (erase_subset _ _)⟩,f.2⟩
  have lo : NearScore (rename ι J) (X.image ι) (rename ι M) h := by
    intro y i F f
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    have eq : (X.erase x).image ι = (X.image ι).erase (ι x) := by
      ext t; simp only [mem_image,mem_erase]; grind
    rw [← eq] at f
    obtain ⟨N,n,rfl⟩ := unrenamePM inj f
    rw [intersectionSize inj]
    exact low x j _ ⟨(insideIff.mp n.1).1,n.2⟩
  have sj : Simple J := fun e i => s _ (mem_filter.mp i).1
  have v : verts (rename ι J) ⊆ X.image ι := by
    rw [renameVerts]
    exact image_mono _ (insideVerts _ _)
  have j : Match J M := insideIff.mpr ⟨m,u⟩
  have r := coneWithLabel (renameSimple inj sj) v (renameFC inj fc')
    fresh (renameMatch inj j) lo
  rw [renameVerts,card_sdiff_of_subset (image_mono _ u),card_image_of_injective _ inj,
      card_image_of_injective _ inj,rename,card_image_of_injective _ (edgeEmbedding inj)] at r
  rw [card_sdiff_of_subset u]
  refine ⟨r,?_⟩
  have := card_le_card u
  rw [m.count] at this r ⊢
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  omega

theorem coneTheorem (s : Simple G) (fc : FC G X) (m : Match G M)
    (u : verts M ⊆ X) (low : NearScore G X M h) :
    M.card ≤ (X \ verts M).card * h ∧ X.card ≤ (X \ verts M).card * (2*h+1) :=
  coneInjective (ι := some) (fun _ _ j => Option.some.inj j) none
    (by simp) s fc m u low

theorem globalColumn (s : Simple G) (v : verts G ⊆ X) (w : Witness G M h)
    (i : U ∈ blocks G (Dset G X)) : U.card ≤ 3*(2*h+1) := by
  have l : NearScore G U (inside M U) h := by
    intro x j F f
    obtain ⟨N,n,t⟩ := exposedColumn v i j f
    exact (card_le_card (inter_subset_inter t (show inside M U ⊆ M from filter_subset _ _))).trans
      ((bestGe n.toMatch n.size M).trans w.2.2)
  have u := (memBlocks.mp i).1.1.trans (show Dset G X ⊆ X from filter_subset _ _)
  have a := portIdentity (matchHoles v w.1) u
  have b := dPortSlack v w.1 w.2.1 i
  have r := insidePart w.1 U
  have sz : (U \ verts (inside M U)).card ≤ 3 := by
    rw [card_sdiff_of_subset (insideVerts M U),r.count]; omega
  exact (coneTheorem s (gallaiFC (memBlocks.mp i)) r (insideVerts _ _) l).2.trans
    (Nat.mul_le_mul_right _ sz)

theorem columnFifteen (s : Simple G) (v : verts G ⊆ X) (w : Witness G M 2)
    (i : U ∈ blocks G (Dset G X)) : U.card ≤ 15 := globalColumn s v w i

end C3
