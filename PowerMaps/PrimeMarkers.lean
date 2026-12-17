import Mathlib
import PowerMaps.MarkerRigidity

namespace MarkerRigidity
variable {p : ℕ} [Fact p.Prime]

theorem lawsPrime : Laws (ZMod p) := by
  constructor
  · exact add_zero
  · exact zero_add
  · exact add_assoc
  · intros; abel
  · intros; abel
  · intros; abel
  · exact sub_add_cancel
  · exact mul_add
  · exact mul_zero
  · exact zero_mul
  · exact fun _ _ h => sub_ne_zero.mpr h
  · exact fun u v hu => ⟨v / u, div_mul_cancel₀ v hu⟩
  · intro u hu P start step x
    have walk (n : ℕ) : P ((n : ZMod p) * u) := by
      induction n with
      | zero => simpa using start
      | succ n ih => simpa [Nat.cast_succ, add_mul] using step _ ih
    simpa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hu] using walk (x / u).val

theorem affinePrime (D : ZMod p → Prop) (f g h : ZMod p → ZMod p)
    (matching : ∀ i d, D d → g (i + d) = f i + h d)
    (d e : ZMod p) (hd : D d) (he : D e) (hne : d ≠ e) (himage : h d ≠ h e) :
    ∃ a c : ZMod p, a ≠ 0 ∧ (∀ x, g x = g 0 + a*x) ∧
      (∀ x, f x = g 0 - c + a*x) ∧ ∀ x, D x → h x = c + a*x := by
  obtain ⟨a,c,ha,hg,hh⟩ := affine lawsPrime D f g h matching d e hd he hne himage
  refine ⟨a,c,ha,hg,?_,hh⟩
  intro x
  have eq := matching x d hd
  rw [hg, hh d hd, mul_add] at eq
  linear_combination -eq
end MarkerRigidity
#print axioms MarkerRigidity.affinePrime
