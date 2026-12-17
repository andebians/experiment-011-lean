import PowerMaps.Reconstruction
import PowerMaps.RecoverColors
open SemidirectProduct
namespace Reconstruction
variable {A B : Type} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]
  (φ : B →* MulAut A) (cop : (Fintype.card A).Coprime (Fintype.card B))

-- The fibre over b is parametrized by u modulo the fixed subgroup.
def liftAt (b : B) (u : A) : A ⋊[φ] B := point φ b u 1

omit [Fintype A] [Fintype B] in
theorem sameLift (b : B) (u v : A) :
    liftAt φ b u = liftAt φ b v ↔ φ b (u/v) = u/v := by
  rw [← ker, map_div, div_eq_one]
  constructor
  · intro e
    have h : delta φ b u * 1 = delta φ b v * 1 := congrArg SemidirectProduct.left e
    simpa using h
  · intro e
    simp [liftAt,point,e]

omit [Fintype A] [Fintype B] in
theorem liftPower (b : B) (u : A) (r : ℕ) :
    (liftAt φ b u)^r = liftAt φ (b^r) u := by
  simpa [liftAt] using powers φ b u 1 (map_one _) (r : ℤ)

omit [Fintype A] in
theorem liftTorsion (b : B) (u : A) :
    (liftAt φ b u) ^ Fintype.card B = 1 := by
  rw [liftPower,pow_card_eq_one]
  apply SemidirectProduct.ext
  · change delta φ 1 u * 1 = 1
    rw [(ker φ 1 u).mpr (by simp),one_mul]
  · rfl

include cop in
theorem allLifts (y : A ⋊[φ] B) (hy : y ^ Fintype.card B = 1) :
    ∃ u, liftAt φ y.right u = y := by
  obtain ⟨b,u,c,hc,rfl⟩ := coordinates φ cop y
  have ht := powers φ b u c hc (Fintype.card B : ℤ)
  rw [zpow_natCast,hy,zpow_natCast,pow_card_eq_one,zpow_natCast] at ht
  have h : c ^ Fintype.card B = 1 := by
    have eq : delta φ 1 u * c ^ Fintype.card B = 1 := congrArg SemidirectProduct.left ht.symm
    rwa [(ker φ 1 u).mpr (by simp),one_mul] at eq
  have e : c = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
    (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one pow_card_eq_one)
      (orderOf_dvd_of_pow_eq_one h)))
  subst c
  exact ⟨u,rfl⟩

abbrev Fixed (b : B) := {u : A // φ b u = u}
abbrev Above (b : B) (r : ℕ) (v : A) :=
  {y : A ⋊[φ] B // y.right = b ∧ y ^ Fintype.card B = 1 ∧ y^r = liftAt φ (b^r) v}

-- A fibre of the edge map has |F_parent| / |F_child| elements.
include cop in
theorem edgeCount (b : B) (r : ℕ) (v : A) :
    Nat.card (Above φ b r v) * Nat.card (Fixed φ b) = Nat.card (Fixed φ (b^r)) := by
  classical
  let g : Fixed φ (b^r) → Above φ b r v := fun z =>
    ⟨liftAt φ b (z.val*v), rfl, liftTorsion φ _ _, by
      rw [liftPower,sameLift,mul_div_cancel_right]; exact z.property⟩
  have sur : Function.Surjective g := by
    rintro ⟨y,hy,hk,hr⟩
    obtain ⟨u,hu⟩ := allLifts φ cop y hk
    rw [hy] at hu
    rw [← hu,liftPower,sameLift] at hr
    refine ⟨⟨u/v,hr⟩,Subtype.ext ?_⟩
    change liftAt φ b (u/v*v) = y
    rwa [div_mul_cancel]
  choose rep hrep using sur
  have inc (x : A) (hx : φ b x = x) : φ (b^r) x = x := by
    have e := (sameLift φ b x 1).mpr (by simpa using hx)
    have h := congrArg (fun y => y^r) e
    change (liftAt φ b x)^r = (liftAt φ b 1)^r at h
    rw [liftPower,liftPower,sameLift,div_one] at h
    exact h
  let k : Above φ b r v × Fixed φ b → Fixed φ (b^r) := fun w =>
    ⟨w.2.val * (rep w.1).val,by rw [map_mul,inc _ w.2.property,(rep w.1).property]⟩
  have sectionEq (w : Above φ b r v × Fixed φ b) : g (k w) = w.1 := by
    refine Eq.trans ?_ (hrep w.1)
    apply Subtype.ext
    change liftAt φ b (w.2.val * (rep w.1).val * v) = liftAt φ b ((rep w.1).val * v)
    rw [sameLift,mul_assoc,mul_div_cancel_right]
    exact w.2.property
  have inj : Function.Injective k := by
    rintro ⟨y,u⟩ ⟨z,t⟩ eq
    have yz : y = z := (sectionEq (y,u)).symm.trans ((congrArg g eq).trans (sectionEq (z,t)))
    subst z
    have w : u.val * (rep y).val = t.val * (rep y).val := congrArg Subtype.val eq
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel w))
  have onto : Function.Surjective k := by
    intro z
    have eq : liftAt φ b (z.val*v) = liftAt φ b ((rep (g z)).val*v) :=
      congrArg Subtype.val (hrep (g z)).symm
    rw [sameLift,mul_div_mul_right_eq_div] at eq
    refine ⟨(g z,⟨_,eq⟩),Subtype.ext ?_⟩
    exact div_mul_cancel _ _
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective k ⟨inj,onto⟩)
end Reconstruction
#print axioms Reconstruction.edgeCount
