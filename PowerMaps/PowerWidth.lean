import PowerMaps.Uniform
import PowerMaps.TreeSize

namespace TreeTests
open Test
open scoped Classical
variable {A G : Type} [CommGroup G] [Fintype G] {p n : ℕ} [hp : Fact p.Prime]

def isEdge : Test (Set A) → Bool
  | branch _ => true
  | _ => false

-- The auxiliary slot bound keeps the syntax finite. Only branches cost vertices.
def thin (r w : ℕ) : ℕ → Test (Set A) → Prop
  | 0, t => ∃ s, t = mark s
  | k+1, t => (∃ s, t = mark s) ∨
      ∃ l : List (Test (Set A)), l.length ≤ w ∧ (l.filter isEdge).length ≤ r ∧
        (∀ z ∈ l, thin r w k z) ∧ t = branch (glue l)

theorem thinAllowed {r w k : ℕ} {t : Test (Set A)} (ht : thin r w k t) : allowed w k w t := by
  induction k generalizing t with
  | zero => exact ht
  | succ k ih =>
    rcases ht with h|⟨l,b,_,ok,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨l,b,fun z hz => ih (ok z hz),rfl⟩

theorem thinUp {r w k : ℕ} {t : Test (Set A)} (ht : thin r w k t) : thin r w (k+1) t := by
  induction k generalizing t with
  | zero => exact Or.inl ht
  | succ k ih =>
    rcases ht with h|⟨l,b,a,ok,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨l,b,a,fun z hz => ih (ok z hz),rfl⟩

theorem thinVertices {r w k : ℕ} {t : Test (Set A)} (ht : thin r w k t) :
    edges (shape t) ≤ ∑ i ∈ Finset.range k, r^i := by
  induction k generalizing t with
  | zero =>
    obtain ⟨s,rfl⟩ := ht
    simp [edges,shape]
  | succ k ih =>
    rcases ht with ⟨s,rfl⟩|⟨l,slots,a,ok,rfl⟩
    · simp [edges,shape]
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',← Finset.mul_sum]
    change edges (shape (glue l)) + 1 ≤ _
    apply Nat.add_le_add_right
    apply le_trans _ (Nat.mul_le_mul_right _ a)
    clear a slots
    induction l with
    | nil => simp [glue,shape,edges]
    | cons z l h =>
      obtain ⟨hz,hl⟩ := List.forall_mem_cons.mp ok
      change edges (shape z) + edges (shape (glue l)) ≤ _
      have step := h hl
      by_cases he : isEdge z = true
      · rw [List.filter_cons_of_pos he,List.length_cons,add_mul,one_mul,add_comm (_ * _)]
        exact Nat.add_le_add (ih hz) step
      · have zero : edges (shape z) = 0 := by
          cases k with
          | zero => obtain ⟨s,rfl⟩ := hz; rfl
          | succ k =>
            rcases hz with ⟨s,rfl⟩|⟨_,_,_,_,rfl⟩
            · rfl
            · exact False.elim (he rfl)
        rw [zero,zero_add,List.filter_cons_of_neg he]
        exact step

abbrev powerPart (G : Type) [CommGroup G] (p : ℕ) := (powMonoidHom (α := G) p).range
noncomputable def powerRank (G : Type) [CommGroup G] (p : ℕ) :=
  Nat.log p (degree (powerPart G p) p)

theorem prune (P : IsPGroup p G) (f : Test (Set A) → Subgroup G)
    (inPart : ∀ t, isEdge t = true → f t ≤ powerPart G p)
    (l : List (Test (Set A))) {r : ℕ} (bound : powerRank G p ≤ r)
    (pos : 0 < r ∨ l.filter isEdge = []) :
    ∃ u : List (Test (Set A)), u ⊆ l ∧ u.length ≤ l.length ∧
      (u.filter isEdge).length ≤ r ∧ meetList f u = meetList f l := by
  by_cases small : (l.filter isEdge).length ≤ r
  · exact ⟨l,by rfl,le_rfl,small,rfl⟩
  have hr : 0 < r := pos.resolve_right (fun h => small (by simp [h]))
  let K := powerPart G p
  let g (t : Test (Set A)) := (f t).comap K.subtype
  obtain ⟨v,sub,len,eq⟩ := breadth (P.to_subgroup K) g l
  have b : v.length ≤ r := len.trans bound
  have pick : ∃ z ∈ l, isEdge z = true := by
    by_contra! hn
    exact small (by rw [List.filter_eq_nil_iff.mpr hn]; simp)
  obtain ⟨z,hz,ez⟩ := pick
  have aux : ∃ u : List (Test (Set A)), u ⊆ l ∧ v ⊆ u ∧ u.length ≤ r+1 ∧
      (u.filter isEdge).length ≤ r ∧ ∃ t ∈ u, isEdge t = true := by
    by_cases h : ∃ t ∈ v, isEdge t = true
    · exact ⟨v,sub,by rfl,by omega,(List.length_filter_le _ _).trans b,h⟩
    push Not at h
    refine ⟨z::v,List.cons_subset.mpr ⟨hz,sub⟩,List.subset_cons_of_subset _ (by rfl),
      by simp; omega,?_,z,by simp,ez⟩
    rw [List.filter_cons_of_pos ez,List.filter_eq_nil_iff.mpr h]
    exact hr
  obtain ⟨u,s,t,a,e,y,hy,ey⟩ := aux
  have bl := List.length_filter_le isEdge l
  refine ⟨u,s,by omega,e,le_antisymm ?_ ?_⟩
  · intro x hx
    have hxK : x ∈ K := inPart y ey ((meetMem f u x).mp hx y hy)
    have hm : (⟨x,hxK⟩ : K) ∈ meetList g v :=
      (meetMem _ _ _).mpr fun j hj => (meetMem f u x).mp hx j (t hj)
    rw [eq] at hm
    exact (meetMem _ _ _).mpr fun j hj => (meetMem g l _).mp hm j hj
  · exact fun x hx => (meetMem _ _ _).mpr fun j hj => (meetMem f l x).mp hx j (s hj)
end TreeTests
