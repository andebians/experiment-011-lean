import PowerMaps.Fibres
import PowerMaps.Narrow
namespace Reconstruction
open TreeTests SemidirectProduct
open scoped Classical
variable {A B : Type} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]
  (φ : B →* MulAut A) (cop : (Fintype.card A).Coprime (Fintype.card B))
abbrev Kids (y : A ⋊[φ] B) (r : ℕ) :=
  {z : A ⋊[φ] B // z ^ Fintype.card B = 1 ∧ z^r = y}

local instance semiFinite : Finite (A ⋊[φ] B) :=
  Finite.of_injective (fun x => (x.left,x.right)) (fun _ _ h =>
    SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable local instance kidsType (y : A ⋊[φ] B) (r : ℕ) : Fintype (Kids φ y r) :=
  Fintype.ofFinite _

include cop in
theorem weighted [DecidableEq B] (y : A ⋊[φ] B) (hy : y ^ Fintype.card B = 1) (r : ℕ) (F : B → ℤ) :
    ∑ z : Kids φ y r, (Nat.card (Fixed φ z.val.right) : ℤ) * F z.val.right =
      (Nat.card (Fixed φ y.right) : ℤ) * ∑ b : B, if b^r = y.right then F b else 0 := by
  obtain ⟨v,hv⟩ := allLifts φ cop y hy
  let g (z : Kids φ y r) := z.val.right
  rw [← Fintype.sum_fiberwise g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let S := {z : Kids φ y r // g z = b}
  have line : (∑ z : S, (Nat.card (Fixed φ z.val.val.right) : ℤ) * F z.val.val.right) =
      (Nat.card S : ℤ) * ((Nat.card (Fixed φ b) : ℤ) * F b) := by
    rw [Nat.card_eq_fintype_card,← nsmul_eq_mul,← Finset.card_univ (α := S),← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z _
    rw [show z.val.val.right = b from z.property]
  rw [line]
  split
  · rename_i h
    have e : liftAt φ (b^r) v = y := by rw [h,hv]
    let E : S ≃ Above φ b r v :=
      { toFun := fun z => ⟨z.val.val,z.property,z.val.property.1,z.val.property.2.trans e.symm⟩
        invFun := fun z => ⟨⟨z.val,z.property.2.1,z.property.2.2.trans e⟩,z.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr E,← mul_assoc,← Nat.cast_mul,edgeCount φ cop,h]
  · rename_i h
    have : IsEmpty S := ⟨fun z => h (by
      rw [← show z.val.val.right = b from z.property]
      change (rightHom z.val.val)^r = _
      rw [← map_pow,z.val.property.2]; rfl)⟩
    simp

variable {A' B' : Type} [CommGroup A'] [CommGroup B'] [Fintype A'] [Fintype B']
  (ψ : B' →* MulAut A') (cop' : (Fintype.card A').Coprime (Fintype.card B'))
  [DecidableEq B] [DecidableEq B']

include cop cop' in
theorem liftCounts (r : ℕ) (α : A ≃ A') (f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'))
    (torsion : ∀ y, y ^ Fintype.card B = 1 ↔ f y ^ Fintype.card B' = 1)
    (power : ∀ y, f (y^r) = f y ^ r)
    (col : ∀ y, y ^ Fintype.card B = 1 → ∀ x, φ y.right x = x ↔ ψ (f y).right (α x) = α x)
    (t : Test (Set A)) (y : A ⋊[φ] B) (hy : y ^ Fintype.card B = 1) :
    contains r (fun b => {x | φ b x = x}) y.right t =
      contains r (fun b => {x | ψ b (α x) = α x}) (f y).right t := by
  have sz (z) (hz : z ^ Fintype.card B = 1) :
      Nat.card (Fixed φ z.right) = Nat.card (Fixed ψ (f z).right) :=
    Nat.card_congr (α.subtypeEquiv (col z hz))
  induction t generalizing y with
  | unit => rfl
  | mark s =>
    have eq : {x | φ y.right x = x} = {x | ψ (f y).right (α x) = α x} := Set.ext (col y hy)
    simp only [contains,eq]
  | join a b ia ib => rw [contains,contains,ia y hy,ib y hy]
  | branch a ih =>
    have ne : (Nat.card (Fixed φ y.right) : ℤ) ≠ 0 := by
      have : Nonempty (Fixed φ y.right) := ⟨⟨1,map_one _⟩⟩
      exact_mod_cast Nat.card_pos.ne'
    apply mul_left_cancel₀ ne
    rw [contains,contains,← weighted φ cop y hy r (fun z => contains r (fun b => {x | φ b x = x}) z a),sz y hy,← weighted ψ cop' (f y) ((torsion _).mp hy) r (fun z => contains r (fun b => {x | ψ b (α x) = α x}) z a)]
    let E : Kids φ y r ≃ Kids ψ (f y) r := f.subtypeEquiv fun z =>
      and_congr (torsion z) (by rw [← power,f.injective.eq_iff])
    apply Fintype.sum_equiv E
    intro z
    rw [sz _ z.property.1,ih _ z.property.1]
    rfl
end Reconstruction
#print axioms Reconstruction.liftCounts
