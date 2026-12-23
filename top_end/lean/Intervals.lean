module
public import GeneralTop

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
namespace Line
variable {G F M : Edges ℕ} {s t n x y i j k l : ℕ} {D E : ℕ → ℕ → Prop}

def graph (n : ℕ) (D : ℕ → ℕ → Prop) : Edges ℕ :=
  (((range n) ×ˢ (range n)).filter fun p => p.1 < p.2 ∧ D p.1 p.2).image
    (fun p => {p.1,p.2})

theorem graphMem {e : Finset ℕ} :
    e ∈ graph n D ↔ ∃ x y, x < y ∧ y < n ∧ D x y ∧ e = {x,y} := by
  simp only [graph,mem_image,mem_filter,mem_product,mem_range,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨_,h⟩,l,r⟩,e⟩
    exact ⟨x,y,l,h,r,e.symm⟩
  rintro ⟨x,y,l,h,r,e⟩
  exact ⟨x,y,⟨⟨l.trans h,h⟩,l,r⟩,e.symm⟩

theorem pairMem (l : x < y) (r : y < n) :
    ({x,y} : Finset ℕ) ∈ graph n D ↔ D x y := by
  constructor
  · intro e
    obtain ⟨a,b,t,_,g,eq⟩ := graphMem.mp e
    have i := eq.subset (show x ∈ ({x,y} : Finset ℕ) by simp)
    have j := eq.subset (show y ∈ ({x,y} : Finset ℕ) by simp)
    simp only [mem_insert,mem_singleton] at i j
    rwa [show x=a by omega,show y=b by omega]
  exact fun g => graphMem.mpr ⟨x,y,l,r,g,rfl⟩

theorem graphBound (n : ℕ) (D : ℕ → ℕ → Prop) : verts (graph n D) ⊆ range n := by
  intro a h
  obtain ⟨e,z,t⟩ := memV.mp h
  obtain ⟨x,y,l,r,_,rfl⟩ := graphMem.mp z
  simp only [mem_insert,mem_singleton] at t
  exact mem_range.mpr (by omega)

theorem bound (m : Match (graph n D) M) : 2*M.card ≤ n := by
  have := card_le_card ((vmono m.sub).trans (graphBound n D))
  rwa [card_range,m.count] at this

theorem span (m : Match (graph n D) M) (h : 2*M.card = n) :
    verts M = range n :=
  eq_of_subset_of_card_le ((vmono m.sub).trans (graphBound n D)) (by rw [card_range,m.count,h])

theorem graphSub (h : ∀ a b, a < b → b < n → D a b → E a b) :
    graph n D ⊆ graph n E := by
  intro e i
  obtain ⟨a,b,l,u,t,rfl⟩ := graphMem.mp i
  exact graphMem.mpr ⟨a,b,l,u,h a b l u t,rfl⟩

theorem graphMatch (h : ∀ a b, a < b → b < n → D a b → E a b)
    (d : ∀ a b c f, a < b → b < n → D a b → c < f → f < n → D c f →
      a = c ∨ a = f ∨ b = c ∨ b = f → a = c ∧ b = f) :
    Match (graph n E) (graph n D) := by
  refine ⟨graphSub h,?_,?_⟩
  · intro e i
    obtain ⟨a,b,l,_,_,rfl⟩ := graphMem.mp i
    exact card_pair l.ne
  intro e u x i j s t
  obtain ⟨a,b,l,r,h,rfl⟩ := graphMem.mp i
  obtain ⟨c,f,z,y,g,rfl⟩ := graphMem.mp j
  simp only [mem_insert,mem_singleton] at s t
  obtain ⟨rfl,rfl⟩ := d _ _ _ _ l r h z y g (by omega)
  rfl

theorem graphMax (m : Match (graph (2*n) D) (graph (2*n) E))
    (total : ∀ x < 2*n, ∃ a b, a < b ∧ b < 2*n ∧ E a b ∧ (x = a ∨ x = b)) :
    MaxM (graph (2*n) D) (graph (2*n) E) ∧ nu (graph (2*n) D) = n := by
  have s : range (2*n) ⊆ verts (graph (2*n) E) := by
    intro x l
    obtain ⟨a,b,t,h,g,i⟩ := total x (mem_range.mp l)
    exact memV.mpr ⟨_,graphMem.mpr ⟨a,b,t,h,g,rfl⟩,by simpa using i⟩
  obtain ⟨F,f⟩ := maximum (graph (2*n) D)
  have a := bound f.toMatch
  have b := card_le_card s
  rw [card_range,m.count] at b
  rw [f.size] at a
  have := m.le
  exact ⟨⟨m,by omega⟩,by omega⟩

theorem incident (m : Match (graph n D) M) (h : 2*M.card = n) (l : x < n) :
    ∃ a b, a < b ∧ b < n ∧ D a b ∧ ({a,b} : Finset ℕ) ∈ M ∧ (x = a ∨ x = b) := by
  obtain ⟨e,z,t⟩ := memV.mp (show x ∈ verts M by rw [span m h]; exact mem_range.mpr l)
  obtain ⟨a,b,i,j,g,rfl⟩ := graphMem.mp (m.sub z)
  exact ⟨a,b,i,j,g,z,by simpa using t⟩

theorem clash (m : Match G M) {a b c d : ℕ} (v : ({a,b} : Finset ℕ) ∈ M)
    (w : ({c,d} : Finset ℕ) ∈ M) (l : a < b) (r : c < d)
    (t : a=c ∨ a=d ∨ b=c ∨ b=d) : a=c ∧ b=d := by
  have eq : ({a,b} : Finset ℕ) = {c,d} := by
    rcases t with e|e|e|e
    · exact m.uniq v w (show a ∈ ({a,b} : Finset ℕ) by simp) (by simp [e])
    · exact m.uniq v w (show a ∈ ({a,b} : Finset ℕ) by simp) (by simp [e])
    · exact m.uniq v w (show b ∈ ({a,b} : Finset ℕ) by simp) (by simp [e])
    exact m.uniq v w (show b ∈ ({a,b} : Finset ℕ) by simp) (by simp [e])
  have i := eq.subset (show a ∈ ({a,b} : Finset ℕ) by simp)
  have j := eq.subset (show b ∈ ({a,b} : Finset ℕ) by simp)
  simp only [mem_insert,mem_singleton] at i j
  omega

def line (x y : ℕ) := y = x+1
def odd (x y : ℕ) := y = x+1 ∧ x%2 = 1
def even (x y : ℕ) := y = x+1 ∧ x%2 = 0

theorem diagonal (h : ∀ x y, x < y → y < 2*n → even x y → D x y) :
    MaxM (graph (2*n) D) (graph (2*n) even) ∧ nu (graph (2*n) D) = n := by
  apply graphMax (graphMatch h (by unfold even; intros; omega))
  intro x h
  exact ⟨x-x%2,x-x%2+1,by omega,by omega,⟨rfl,by omega⟩,by omega⟩

theorem oddCard (h : 0 < n) : (graph (2*n) odd).card = n-1 := by
  let f := fun i : ℕ => ({2*i+1,2*i+2} : Finset ℕ)
  have eq : graph (2*n) odd = (range (n-1)).image f := by
    ext e
    rw [graphMem,mem_image]
    constructor
    · rintro ⟨x,y,l,b,⟨i,z⟩,rfl⟩
      refine ⟨x/2,mem_range.mpr (by omega),?_⟩
      unfold f
      rw [show 2*(x/2)+1=x by omega,show 2*(x/2)+2=y by omega]
    rintro ⟨i,z,rfl⟩
    rw [mem_range] at z
    exact ⟨2*i+1,2*i+2,by omega,by omega,⟨rfl,by omega⟩,rfl⟩
  have inj : Function.Injective f := by
    intro i j e
    have a := e.subset (show 2*i+1 ∈ f i by simp [f])
    have b := e.symm.subset (show 2*j+1 ∈ f j by simp [f])
    simp only [f,mem_insert,mem_singleton] at a b
    omega
  rw [eq,card_image_of_injective _ inj,card_range]

end Line
end TopEnd
