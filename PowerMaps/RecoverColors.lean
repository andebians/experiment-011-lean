import PowerMaps.Primary
import PowerMaps.DiagonalReduction
open SemidirectProduct
namespace Primary
variable {A B A' B' : Type} [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  {φ : B →* MulAut A} {ψ : B' →* MulAut A'} {m n : ℕ}

-- The input is merely a set bijection respecting the two radical power maps.
theorem colors (cop : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (pa : ∀ x : A, x^m = 1) (qb : ∀ b : B, b^n = 1)
    (pa' : ∀ x : A', x^m = 1) (qb' : ∀ b : B', b^n = 1)
    (f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'))
    (u : ∀ x, f (x^rad m) = f x ^ rad m)
    (v : ∀ x, f (x^rad n) = f x ^ rad n) :
    ∃ α : A ≃ A', (∀ x, f (inl x) = inl (α x)) ∧
      (∀ x, α (x^rad m) = (α x)^rad m) ∧
      (∀ y, y^n = 1 ↔ (f y)^n = 1) ∧
      (∀ y, y^n = 1 → ∀ x, φ y.right x = x ↔ ψ (f y).right (α x) = α x) := by
  obtain ⟨_,l,r,adj⟩ := recover cop hm hn (PowerIncidence.exponent φ pa qb)
    (PowerIncidence.exponent ψ pa' qb') f u v
  have ax (x : A) : (inl x : A ⋊[φ] B)^m = 1 := by rw [← map_pow,pa,map_one]
  have pure {N T : Type} [CommGroup N] [CommGroup T] {ρ : T →* MulAut N}
      (kill : ∀ b : T, b^n = 1) (z : N ⋊[ρ] T) (hz : z^m = 1) : z = inl z.left := by
    have h : z.right^m = 1 := by
      change (rightHom z)^m = 1
      rw [← map_pow,hz,map_one]
    exact SemidirectProduct.ext rfl (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
      (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
        (orderOf_dvd_of_pow_eq_one (kill _)))))
  let g (x : A) := (f (inl x)).left
  have hg (x : A) : f (inl x) = inl (g x) := pure qb' _ ((l _).mp (ax x))
  have gi : Function.Injective g := by
    intro x y h
    apply (inl_injective (φ := φ))
    apply f.injective
    rw [hg,hg,h]
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨z,hz⟩ := f.surjective (inl y)
    have az : z^m = 1 := (l z).mpr (by rw [hz,← map_pow,pa',map_one])
    refine ⟨z.left,?_⟩
    apply (inl_injective (φ := ψ))
    rw [← hg, ← pure qb z az,hz]
  refine ⟨Equiv.ofBijective g ⟨gi,gs⟩,hg,?_,r,?_⟩
  · intro x
    change g _ = (g x)^_
    apply (inl_injective (φ := ψ))
    rw [← hg, map_pow, u, hg, map_pow]
  · intro y hy x
    have hx := adj _ _ (ax x) hy
    rw [hg, PowerIncidence.adjacent, PowerIncidence.adjacent] at hx
    exact hx
end Primary
#print axioms Primary.colors
