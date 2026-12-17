import Mathlib
open SemidirectProduct
attribute [-simp] SemidirectProduct.mk_eq_inl_mul_inr
namespace Reconstruction
variable {A B A' B' : Type} [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  (φ : B →* MulAut A) (ψ : B' →* MulAut A')

def delta (b : B) : A →* A where
  toFun u := u / φ b u
  map_one' := by simp
  map_mul' x y := by simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem ker (b : B) (u : A) : delta φ b u = 1 ↔ φ b u = u := by
  change u / φ b u = 1 ↔ _
  rw [div_eq_one, eq_comm]

def point (b : B) (u c : A) : A ⋊[φ] B := ⟨delta φ b u * c,b⟩

theorem conj (b : B) (u c : A) :
    point φ b u c = inl u * (inl c * inr b) * (inl u)⁻¹ := by
  rw [← map_inv]
  apply SemidirectProduct.ext
  · simp [point,delta, mul_left, mul_right, inl, inr, div_eq_mul_inv]
    simp [mul_comm, mul_assoc, mul_left_comm]
  · simp [point, mul_right, inl, inr]

theorem comm (b : B) (c : A) (hc : φ b c = c) :
    Commute (inl c : A ⋊[φ] B) (inr b) := by
  show _ * _ = _ * _
  apply SemidirectProduct.ext <;> simp [mul_left, mul_right, inl, inr, hc]

theorem powers (b : B) (u c : A) (hc : φ b c = c) (t : ℤ) :
    point φ b u c ^ t = point φ (b^t) u (c^t) := by
  rw [conj, conj_zpow, (comm φ b c hc).mul_zpow, ← map_zpow, ← map_zpow, ← conj]

theorem fixedPower (b : B) (c : A) (hc : φ b c = c) (t : ℤ) :
    φ (b^t) (c^t) = c^t := by
  have h := (comm φ b c hc).zpow_zpow t t
  rw [← map_zpow, ← map_zpow] at h
  have e := congrArg SemidirectProduct.left h.eq
  simpa [mul_left, inl, inr] using e.symm

variable [Fintype A] [Fintype B]
variable (cop : (Fintype.card A).Coprime (Fintype.card B))
include cop in
theorem disjoint (b : B) (u : A) (h : φ b (delta φ b u) = delta φ b u) :
    delta φ b u = 1 := by
  have e : point φ b u 1 = point φ b 1 (delta φ b u) := by simp [point]
  have t := congrArg (fun x => x ^ (Fintype.card B : ℤ)) e
  change point φ b u 1 ^ (Fintype.card B : ℤ) =
    point φ b 1 (delta φ b u) ^ (Fintype.card B : ℤ) at t
  rw [powers φ b u 1 (map_one _), powers φ b 1 _ h, zpow_natCast, pow_card_eq_one,
    one_zpow, zpow_natCast] at t
  have hb : delta φ b u ^ Fintype.card B = 1 := by
    simpa [point,delta] using (congrArg SemidirectProduct.left t).symm
  obtain ⟨i,j,hij⟩ := cop.isCoprime
  calc
    _ = delta φ b u ^ (1 : ℤ) := (zpow_one _).symm
    _ = _ := by rw [← hij, zpow_add, mul_comm i, mul_comm j, zpow_mul, zpow_mul,
                    zpow_natCast, zpow_natCast, hb, pow_card_eq_one, one_zpow, one_zpow, one_mul]

include cop in
theorem coordinates (x : A ⋊[φ] B) :
    ∃ b u c, φ b c = c ∧ point φ b u c = x := by
  let b := x.right
  let d := delta φ b
  let T : d.range → d.range := fun z => ⟨d z.val, z.val, rfl⟩
  have inj : Function.Injective T := by
    intro z w eq
    have h : d z.val = d w.val := congrArg Subtype.val eq
    have k : φ b (z.val / w.val) = z.val / w.val :=
      (ker φ b _).mp (by change d _ = 1; rw [map_div, h]; simp)
    obtain ⟨v,hv⟩ := d.range.div_mem z.property w.property
    change delta φ b v = z.val / w.val at hv
    rw [← hv] at k
    exact Subtype.ext (div_eq_one.mp (hv.symm.trans (disjoint φ cop b v k)))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨d x.left,x.left,rfl⟩
  have h : d z.val = d x.left := congrArg Subtype.val hz
  obtain ⟨u,hu⟩ := z.property
  refine ⟨b,u,x.left / z.val,(ker φ b _).mp ?_,?_⟩
  · change d _ = 1
    rw [map_div, h]; simp
  · apply SemidirectProduct.ext
    · change d u * (x.left / z.val) = x.left
      rw [hu, mul_comm, div_mul_cancel]
    · rfl

variable (γ : A ≃* A') (β : B ≃ B')
  (colors : ∀ b c, φ b c = c ↔ ψ (β b) (γ c) = γ c)
include cop colors in
theorem descends (b d : B) (u v c e : A) (hc : φ b c = c) (he : φ d e = e)
    (eq : point φ b u c = point φ d v e) :
    point ψ (β b) (γ u) (γ c) = point ψ (β d) (γ v) (γ e) := by
  have bd : b = d := congrArg SemidirectProduct.right eq
  subst d
  have h : delta φ b u * c = delta φ b v * e := congrArg SemidirectProduct.left eq
  have hd : delta φ b (u / v) = e / c := by
    rw [map_div, div_eq_div_iff_mul_eq_mul, h, mul_comm _ e]
  have k := disjoint φ cop b (u/v) (by rw [hd, map_div, hc, he])
  have ce := div_eq_one.mp (hd.symm.trans k)
  subst e
  have r := (colors b _).mp ((ker φ b _).mp k)
  have t := (ker ψ (β b) _).mpr r
  rw [map_div, map_div, div_eq_one] at t
  simp [point,t]

variable [Fintype A'] [Fintype B']
  (cop' : (Fintype.card A').Coprime (Fintype.card B'))
  (powersB : ∀ b (t : ℤ), β (b^t) = (β b)^t)
include cop cop' colors powersB in
theorem reconstructRight :
    ∃ f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'), (∀ x (t : ℤ), f (x^t) = (f x)^t) ∧
      ∀ x, (f x).right = β x.right := by
  choose b u c hc eq using coordinates φ cop
  let f (x : A ⋊[φ] B) := point ψ (β (b x)) (γ (u x)) (γ (c x))
  have rule (d : B) (v e : A) (he : φ d e = e) :
      f (point φ d v e) = point ψ (β d) (γ v) (γ e) :=
    descends φ ψ cop γ β colors _ _ _ _ _ _ (hc _) he (eq _)
  have rev (d : B') (e : A') : ψ d e = e ↔ φ (β.symm d) (γ.symm e) = γ.symm e := by
    simpa using (colors (β.symm d) (γ.symm e)).symm
  have inj : Function.Injective f := by
    intro x y h
    have hh := descends ψ φ cop' γ.symm β.symm rev _ _ _ _ _ _
      ((colors _ _).mp (hc x)) ((colors _ _).mp (hc y)) h
    simpa only [Equiv.symm_apply_apply, MulEquiv.symm_apply_apply, eq] using hh
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨d,v,e,he,rfl⟩ := coordinates ψ cop' y
    refine ⟨point φ (β.symm d) (γ.symm v) (γ.symm e), ?_⟩
    rw [rule _ _ _ ((rev _ _).mp he)]
    simp
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩, ?_, ?_⟩
  · intro x t
    change f (x^t) = (f x)^t
    obtain ⟨d,v,e,he,rfl⟩ := coordinates φ cop x
    rw [powers φ d v e he, rule _ _ _ (fixedPower φ d e he t), rule _ _ _ he,
        powers ψ _ _ _ ((colors _ _).mp he), powersB, map_zpow]
  intro x
  exact congrArg β (congrArg SemidirectProduct.right (eq x))

include cop cop' colors powersB in
theorem reconstruct :
    ∃ f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'), ∀ x (t : ℤ), f (x^t) = (f x)^t := by
  obtain ⟨f,h,_⟩ := reconstructRight φ ψ cop γ β colors cop' powersB
  exact ⟨f,h⟩
end Reconstruction
#print axioms Reconstruction.reconstruct
