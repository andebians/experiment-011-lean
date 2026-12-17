import PowerMaps.Containment
namespace TreeTests
open Test
variable {A : Type}

-- Gluing identifies roots. Each occurrence of branch adds one edge.
def edges : Test Unit → ℕ
  | unit => 0
  | mark _ => 0
  | join a b => edges a + edges b
  | branch a => edges a + 1

private theorem glueBound {l : List (Test (Set A))} {n b : ℕ}
    (len : l.length ≤ b) (bound : ∀ t ∈ l, edges (shape t) ≤ n) :
    edges (shape (glue l)) ≤ b*n := by
  apply le_trans _ (Nat.mul_le_mul_right n len)
  clear len
  induction l with
  | nil => simp [glue,shape,edges]
  | cons t l ih =>
    change edges (shape t) + edges (shape (glue l)) ≤ (l.length+1)*n
    rw [add_mul,one_mul,add_comm _ n]
    exact Nat.add_le_add (bound t (by simp)) (ih (fun z hz => bound z (by simp [hz])))

private theorem inner {w k : ℕ} (t : Test (Set A)) (ht : allowed w k w t) :
    edges (shape t) ≤ ∑ i ∈ Finset.range k, w^i := by
  induction k generalizing t with
  | zero =>
    obtain ⟨a,rfl⟩ := ht
    simp [edges,shape]
  | succ k ih =>
    rcases ht with ⟨a,rfl⟩|⟨l,hl,h,rfl⟩
    · simp [edges,shape]
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',← Finset.mul_sum]
    exact Nat.add_le_add_right (glueBound hl fun z hz => ih z (h z hz)) 1

theorem vertices {w b k : ℕ} (t u : Test (Set A)) (ht : allowed w (k+1) b t)
    (hu : shape u = shape t) :
    edges (shape u) + 1 ≤ 2 + b * ∑ i ∈ Finset.range k, w^i := by
  rw [hu]
  rcases ht with ⟨a,rfl⟩|⟨l,hl,h,rfl⟩
  · simp only [shape,edges]; omega
  have le := glueBound hl (fun z hz => inner z (h z hz))
  simp only [shape,edges]
  omega
end TreeTests
#print axioms TreeTests.vertices

namespace TreeTests
open Test
variable {A : Type} [Finite A]

private theorem lists {X : Type} {s : Set X} (hs : s.Finite) (b : ℕ) :
    {l : List X | l.length ≤ b ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  induction b with
  | zero =>
    apply (Set.finite_singleton ([] : List X)).subset
    simp
  | succ b ih =>
    apply ((hs.image2 List.cons ih).insert []).subset
    rintro (_|⟨x,l⟩) ⟨len,ok⟩
    · simp
    right
    exact ⟨x,ok x (by simp),l,⟨Nat.le_of_succ_le_succ len,fun y hy => ok y (by simp [hy])⟩,rfl⟩

theorem finiteAllowed (w k b : ℕ) : {t : Test A | allowed w k b t}.Finite := by
  induction k generalizing b with
  | zero => exact (Set.finite_range (mark : A → Test A)).subset (fun _ ⟨c,h⟩ => ⟨c,h.symm⟩)
  | succ k ih =>
    apply ((Set.finite_range mark).union ((lists (ih w) b).image (fun l => branch (glue l)))).subset
    rintro t (h|⟨l,len,ok,rfl⟩)
    · obtain ⟨c,e⟩ := h; exact Or.inl ⟨c,e.symm⟩
    exact Or.inr ⟨l,⟨len,ok⟩,rfl⟩

private theorem relabel (t : Test Unit) : {u : Test (Set A) | shape u = t}.Finite := by
  induction t with
  | unit =>
    apply (Set.finite_singleton unit).subset
    intro u
    cases u <;> simp [shape]
  | mark a =>
    apply (Set.finite_range mark).subset
    intro u
    cases u <;> simp [shape]
  | branch t ih =>
    apply (ih.image branch).subset
    intro u
    cases u <;> simp [shape]
  | join s t ih jh =>
    apply (ih.image2 join jh).subset
    intro u
    cases u <;> simp [shape]

theorem finiteTests (w k b : ℕ) :
    {u : Test (Set A) | ∃ t : Test (Set A), allowed w k b t ∧ shape u = shape t}.Finite := by
  apply ((finiteAllowed (A := Set A) w k b).biUnion (fun t _ => relabel (A := A) (shape t))).subset
  rintro u ⟨t,h,e⟩
  exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨h,e⟩⟩
end TreeTests
#print axioms TreeTests.finiteTests
