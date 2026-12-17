import PowerMaps.Histogram
namespace MarkerColumns
open GraphCount Single
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)
  [Fintype (Col D)] (Q : ℕ)

def weightAt (q Q n s : ℕ) := (q-1)*Q^(n-s)
def isolated (q Q n : ℕ) := (q-2)*(q-1)*Q^n

theorem yOne : massOf (yKey D) (yWeight D Q) (yKey D 1) = 1 := by
  have eq (x : Normal q) : yKey D x = yKey D 1 ↔ x = 1 :=
    ⟨fun h => by simpa [yKey] using congrArg Prod.fst h,fun h => by rw [h]⟩
  have z (i : Col D) : dot (1 : Normal q) i = 0 := by cases i <;> simp [dot]
  simp [massOf,eq,yWeight,z]

include ne in
theorem ySum (F : LY q → ℕ) :
    (∑ i, massOf (yKey D) (yWeight D Q) (yName D i) * F i) =
    F (.inl ()) + ((∑ l, weightAt q Q (Fintype.card (Col D)) (len D l) *
      F (.inr (.inl l))) + isolated q Q (Fintype.card (Col D)) * F (.inr (.inr ()))) := by
  simp only [Fintype.sum_sum_type,yName,yOne,yMass,raySize u v ne,noRay u v ne,
    Fintype.sum_unique,one_mul,len,weightAt,isolated]
  simp

include ne in
theorem xSum (pos : 0 < Q) (F : LX D → ℕ) :
    (∑ i, massOf (xKey (D := D)) (xWeight Q) (xName D i) * F i) =
    F (.inl ()) + ((∑ c, (Q-1)*F (.inr (.inl c))) +
      ((∑ l, many Q (len D l) * F (.inr (.inr (.inl l)))) +
      lost D Q * F (.inr (.inr (.inr ()))))) := by
  have z := totalMass xKey (xWeight Q) (xName D) (xInj u v ne) (xCover u v ne)
  have sum : (∑ s : Set (Col D), xWeight Q s) = Q^Fintype.card (Col D) := by
    simpa [Nat.card_eq_fintype_card] using subMass Q pos (Set.univ : Set (Col D))
  rw [sum] at z
  simp only [Fintype.sum_sum_type,xName,emptyMass,singleMass,longMass u v ne Q pos,
    Fintype.card_unit,one_mul,Finset.sum_const,Finset.card_univ,smul_eq_mul] at z
  have rest : massOf (xKey (D := D)) (xWeight Q) (False,{1}) = lost D Q := by unfold lost; omega
  simp only [Fintype.sum_sum_type,xName,emptyMass,singleMass,longMass u v ne Q pos,
    rest,Fintype.sum_unique,one_mul]

noncomputable def degX (s : Set (Col D)) :=
    ∑ y : Normal q, yWeight D Q y * (if y ∈ (xKey s).2 then 1 else 0)

include ne in
theorem degXS (s : Set (Col D)) :
    degX Q s = 1 + ((∑ l, if s ⊆ onLine D l then weightAt q Q (Fintype.card (Col D)) (len D l) else 0)
      + if s = ∅ then isolated q Q (Fintype.card (Col D)) else 0) := by
  let f (i : LY q) := if s ⊆ (yName D i).2 then 1 else 0
  have h (i : LY q) (y : Normal q) (e : yKey D y = yName D i) :
      (if y ∈ (xKey s).2 then 1 else 0) = f i := by
    unfold f
    rw [← e]
    exact if_congr Iff.rfl rfl rfl
  have a : s ⊆ (yKey D 1).2 := by intro c _; change dot 1 c = 0; cases c <;> simp [dot]
  rw [degX,aggregate _ _ _ (yInj u v ne) (yCover D) _ f h,ySum u v ne]
  simp only [f,yName,a,↓reduceIte,Set.subset_empty_iff,mul_ite,mul_one,mul_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : s ⊆ onLine D l <;> simp [h]

end MarkerColumns
