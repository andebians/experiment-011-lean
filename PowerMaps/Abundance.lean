import PowerMaps.MarkerColumns
import PowerMaps.Twists
namespace MarkerColumns
open SemidirectProduct Multiplicative Col
variable {D : Set (ZMod 7)} {K : Type} [Field K] [Fintype K] [CharP K 2]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def colSplit : Col D ≃ ZMod 7 ⊕ ZMod 7 ⊕ D where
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

-- A single normal missing every selected point already yields Q^(14+m) choices.
theorem abundance [Fintype D] {χ : ZMod 7 → K} (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal 7 →* MulAut (Kernel D K)} (act : Acts χ φ) :
    Nat.card (Twists.All (Kernel D K ⋊[φ] Normal 7)) *
      3 ^ (Fintype.card K ^ (14 + Fintype.card D)) ≤
        Nat.card (Twists.Pair (Kernel D K ⋊[φ] Normal 7)) := by
  classical
  let : Fintype (Col D) := Fintype.ofEquiv _ colSplit.symm
  let b : Normal 7 := normal 1 2 0
  have free (u : Kernel D K) (h : φ b u = u) : u = 1 := by
    funext c
    apply toAdd.injective
    change (u c).toAdd = 0
    by_contra hn
    have e := act b u c
    rw [h] at e
    have bad := (faith _).mp ((mul_eq_right₀ hn).mp e.symm)
    cases c <;> simp [b,normal,dot] at bad <;> revert bad <;> decide
  let R (u : Kernel D K) : Kernel D K ⋊[φ] Normal 7 :=
    inl u * inr b * (inl u)⁻¹
  have ri : Function.Injective R := by
    intro u v e
    change inl u * inr b * (inl u)⁻¹ = (inl v * inr b * (inl v)⁻¹ : Kernel D K ⋊[φ] Normal 7) at e
    have hc : Commute (inl (v⁻¹*u) : Kernel D K ⋊[φ] Normal 7) (inr b) := by
      rw [map_mul,map_inv]
      show _ * _ = _ * _
      calc
        _ = (inl v)⁻¹ * (inl u * inr b * (inl u)⁻¹) * inl u := by group
        _ = _ := by rw [e]; group
    exact (inv_mul_eq_one.mp (free _ ((PowerIncidence.adjacent φ _ _).mp hc))).symm
  have kill (x : Normal 7) : x^7 = 1 :=
    Prod.ext (exponent 7 x.1) (Prod.ext (exponent 7 x.2.1) (exponent 7 x.2.2))
  have exp : ∀ x : Kernel D K ⋊[φ] Normal 7, x^14 = 1 :=
    PowerIncidence.exponent (p := 2) (q := 7) φ (fun u => funext fun c => exponent 2 (u c)) kill
  let L (x : Kernel D K ⋊[φ] Normal 7) := x.right.1.toAdd
  have lp (x) (n : ℕ) : L (x^n) = n * L x := by
    change (rightHom (x^n)).1.toAdd = _
    rw [map_pow]
    change n • L x = _
    rw [nsmul_eq_mul]
  have one (u) : L (R u) = 1 := by
    have ht : rightHom (R u) = b := by
      unfold R
      rw [map_mul,map_mul,map_inv]
      change 1 * b * 1⁻¹ = b
      simp
    change (rightHom (R u)).1.toAdd = _
    rw [ht]; rfl
  have seven (u) : R u ^ 7 = 1 := by
    unfold R
    rw [conj_pow,← map_pow,kill,map_one,mul_one,mul_inv_cancel]
  let : Fintype (Kernel D K ⋊[φ] Normal 7) := Fintype.ofInjective
    (fun x => (x.left,x.right)) (fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have key := Twists.bound exp R ri L lp one seven
  have size : Nat.card (Kernel D K) = Fintype.card K ^ (14 + Fintype.card D) := by
    unfold Kernel
    rw [Nat.card_fun, Nat.card_congr (toAdd : Multiplicative K ≃ K),
        Nat.card_congr (colSplit (D := D)), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_sum,Fintype.card_sum,ZMod.card]
    congr 1; omega
  rw [size] at key
  exact key
end MarkerColumns
#print axioms MarkerColumns.abundance

namespace MarkerColumns
open SemidirectProduct
variable {D : Set (ZMod 7)} {K : Type} [Field K] [Fintype K] [CharP K 2]
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem fraction [Fintype D] (m : Fintype.card D = 3)
    {χ : ZMod 7 → K} (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal 7 →* MulAut (Kernel D K)} (act : Acts χ φ) :
    0 < Nat.card (Twists.All (Kernel D K ⋊[φ] Normal 7)) ∧
    Nat.card (Twists.All (Kernel D K ⋊[φ] Normal 7)) *
      3 ^ (2 * Fintype.card K ^ 10) ≤ Nat.card (Twists.Pair (Kernel D K ⋊[φ] Normal 7)) := by
  classical
  let : Fintype (Col D) := Fintype.ofEquiv _ colSplit.symm
  let : Fintype (Kernel D K ⋊[φ] Normal 7) := Fintype.ofInjective
    (fun x => (x.left,x.right)) (fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  constructor
  · have : Nonempty (Twists.All (Kernel D K ⋊[φ] Normal 7)) := ⟨⟨Equiv.refl _,fun _ _ => rfl⟩⟩
    exact Nat.card_pos
  · refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) ?_)) (abundance faith act)
    rw [m,show 14+3 = 7+10 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans Fintype.one_lt_card (Nat.le_self_pow (by decide : 7 ≠ 0) _))
end MarkerColumns
#print axioms MarkerColumns.fraction
