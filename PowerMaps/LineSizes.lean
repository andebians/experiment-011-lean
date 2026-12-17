import PowerMaps.LeftCount
namespace MarkerColumns
open Line Col
open scoped Classical
variable {q : ℕ} [Fact q.Prime] (D : Set (ZMod q)) [Fintype D] [Fintype (Col D)]

def splitCol : Col D ≃ ZMod q ⊕ ZMod q ⊕ D where
  toFun
    | X i => .inl i
    | Y j => .inr (.inl j)
    | Z d => .inr (.inr d)
  invFun
    | .inl i => X i
    | .inr (.inl j) => Y j
    | .inr (.inr d) => Z d
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

theorem nCol : Fintype.card (Col D) = 2*q + Fintype.card D := by
  rw [Fintype.card_congr (splitCol D)]
  simp [ZMod.card]; omega

noncomputable def sizes : Line q → ℕ
  | rowX | rowY => q
  | rowZ => Fintype.card D
  | cross i j => if j-i ∈ D then 3 else 2

theorem sizeLine (l : Line q) : len D l = sizes D l := by
  let f (c : Col D) := if c ∈ onLine D l then 1 else 0
  rw [len,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  have eq : (∑ c, f c) = ∑ a, f ((splitCol D).symm a) :=
    Fintype.sum_equiv (splitCol D).symm _ _ (fun _ => rfl) |>.symm
  change (∑ c, f c) = _
  rw [eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have z (d : ZMod q) : (∑ x : D, if x.val = d then 1 else 0) = if d ∈ D then 1 else 0 := by
    by_cases h : d ∈ D
    · have k (x : D) : x.val = d ↔ x = ⟨d,h⟩ := ⟨fun a => Subtype.ext a,fun a => by rw [a]⟩
      simp [k,h]
    · have k (x : D) : x.val ≠ d := by intro e; exact h (e ▸ x.property)
      simp [k,h]
  have one (i : ZMod q) : (∑ j : ZMod q, if j = i then 1 else 0) = 1 := by simp
  cases l <;> simp [f,sizes,onLine,splitCol,ZMod.card]
  rename_i i j
  have ze := z (j-i)
  convert congrArg₂ (· + ·) (one i) (congrArg₂ (· + ·) (one j) ze) using 1
  · congr 6 <;> funext a <;> split <;> simp_all
  · split <;> decide

variable {M : Type} [CommMonoid M]
@[to_additive sumBySize]
theorem bySize (f : ℕ → M) :
    (∏ l, f (len D l)) = f q^2 * f (Fintype.card D) *
      f 3^(q*Fintype.card D) * f 2^(q*(q-Fintype.card D)) := by
  let g (l : Line q) := f (sizes D l)
  have eq : (∏ l, g l) = ∏ a, g ((lineEquiv q).symm a) :=
    (Fintype.prod_equiv (lineEquiv q).symm _ _ (fun _ => rfl)).symm
  have r (i : ZMod q) : (∏ j, g (cross i j)) = f 3^Fintype.card D * f 2^(q-Fintype.card D) := by
    have shift : (∏ j, g (cross i j)) = ∏ d : ZMod q, if d ∈ D then f 3 else f 2 := by
      symm
      apply Fintype.prod_equiv (Equiv.addRight i)
      intro d
      simp [g,sizes,apply_ite f]
    rw [shift,Finset.prod_ite,Finset.prod_const,Finset.prod_const]
    have a : (Finset.univ.filter (fun d => d ∈ D)).card = Fintype.card D := by
      rw [← Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α := ↥D)]
      exact (Fintype.card_subtype _).symm
    have b := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun d => d ∈ D)
    rw [Finset.card_univ,ZMod.card,a] at b
    rw [a,show (Finset.univ.filter (fun d => d ∉ D)).card = q-Fintype.card D by omega]
  simp_rw [sizeLine D]
  change (∏ l, g l) = _
  rw [eq,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  change _ * (_ * (_ * (∏ i, ∏ j, g (cross i j)))) = _
  simp_rw [r]
  simp [g,sizes,lineEquiv,ZMod.card,sq,mul_pow,← pow_mul,mul_comm,mul_assoc]
end MarkerColumns
#print axioms MarkerColumns.bySize
