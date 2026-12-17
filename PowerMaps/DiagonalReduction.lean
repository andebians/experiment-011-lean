import PowerMaps.PowerIncidence
open SemidirectProduct
namespace PowerIncidence
variable {A B C : Type} [CommGroup A] [CommGroup B]
  {p q : ℕ} (φ : B →* MulAut A)
  (pa : ∀ x : A, x^p = 1) (qb : ∀ b : B, b^q = 1)

private theorem pure (x : A ⋊[φ] B) (h : x.right = 1) : x = inl x.left :=
  SemidirectProduct.ext rfl h

include pa qb in
theorem exponent (x : A ⋊[φ] B) : x^(p*q) = 1 := by
  have e : (x^q).right = 1 := by
    change rightHom (x^q) = 1
    rw [map_pow, qb]
  rw [mul_comm, pow_mul, pure φ _ e, ← map_pow, pa, map_one]

include qb in
theorem leftPure (cop : p.Coprime q) (x : Side (A ⋊[φ] B) p) :
    x.val = inl x.val.left := by
  apply pure
  have a : (x.val.right)^p = 1 := by
    change (rightHom x.val)^p = 1
    rw [← map_pow, x.property.1, map_one]
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one (qb _)))

theorem adjacent (u : A) (y : A ⋊[φ] B) :
    Commute (inl u) y ↔ φ y.right u = u := by
  have h : (inl u * y).left = u * y.left := by
    change u * (φ 1) y.left = _
    simp
  constructor
  · intro t
    have eq := congrArg SemidirectProduct.left t.eq
    rw [h, mul_left, mul_comm u] at eq
    exact (mul_left_cancel eq).symm
  · intro t
    apply SemidirectProduct.ext
    · rw [h, mul_left]
      change u * y.left = y.left * φ y.right u
      rw [t,mul_comm]
    · change 1 * y.right = y.right * 1
      simp

-- Nonzero singleton vectors, support containment and separating normals.
structure Diagonal (φ : B →* MulAut A) (I : C → B → Prop) : Prop where
  axis : ∀ c, ∃ u : A, u ≠ 1 ∧ ∀ b, φ b u = u ↔ I c b
  support : ∀ u : A, u ≠ 1 → ∃ c, ∀ b, φ b u = u → I c b
  distinguish : ∀ c d, c ≠ d → ∃ b : B, b ≠ 1 ∧ I c b ∧ ¬ I d b

include pa qb in
theorem columns (cop : p.Coprime q) {I : C → B → Prop} (diag : Diagonal φ I) :
    Columns (fun (x : Side (A ⋊[φ] B) p) (y : Side (A ⋊[φ] B) q) =>
      Commute x.val y.val) (fun c y => I c y.val.right) := by
  constructor
  · intro c
    obtain ⟨u,hu,h⟩ := diag.axis c
    have ne : (inl u : A ⋊[φ] B) ≠ 1 := by
      intro e
      exact hu (inl_injective (e.trans (map_one _).symm))
    exact ⟨⟨inl u,by rw [← map_pow,pa,map_one],ne⟩,fun y =>
      (adjacent φ u y.val).trans (h _)⟩
  · intro x
    have hx := leftPure φ qb cop x
    have ne : x.val.left ≠ 1 := by
      intro e
      exact x.property.2 (hx.trans (by rw [e,map_one]))
    obtain ⟨c,h⟩ := diag.support _ ne
    refine ⟨c,fun y hy => h _ ((adjacent φ _ y.val).mp ?_)⟩
    rwa [← hx]
  · intro c d h
    by_contra ne
    obtain ⟨b,hb,hc,hd⟩ := diag.distinguish c d ne
    have hn : (inr b : A ⋊[φ] B) ≠ 1 := by
      intro e
      exact hb (inr_injective (e.trans (map_one _).symm))
    exact hd (h ⟨inr b,by rw [← map_pow,qb,map_one],hn⟩ hc)

end PowerIncidence
#print axioms PowerIncidence.columns

namespace PowerIncidence
variable {A B C A' B' C' : Type} [CommGroup A] [CommGroup B]
  [CommGroup A'] [CommGroup B'] {p q : ℕ}
  {φ : B →* MulAut A} {ψ : B' →* MulAut A'}
  {I : C → B → Prop} {J : C' → B' → Prop}

theorem fromCoordinates {K : Type} [One K] [Nontrivial K]
    (coord : A ≃ (C → K)) (zero : coord 1 = fun _ => 1)
    (action : ∀ b u, φ b u = u ↔ ∀ c, coord u c ≠ 1 → I c b)
    (sep : ∀ c d, c ≠ d → ∃ b, b ≠ 1 ∧ I c b ∧ ¬ I d b) :
    Diagonal φ I := by
  classical
  refine ⟨?_,?_,sep⟩
  · intro c
    obtain ⟨k,hk⟩ := exists_ne (1 : K)
    obtain ⟨u,hu⟩ := coord.surjective (fun d => if d = c then k else 1)
    have nc : coord u c ≠ 1 := by simpa [hu] using hk
    refine ⟨u,fun e => nc (by rw [e,zero]),?_⟩
    intro b
    rw [action]
    refine ⟨fun h => h c nc, ?_⟩
    intro h d hd
    by_cases eq : d = c
    · exact eq.symm ▸ h
    · exact (hd (by simp [hu,eq])).elim
  · intro u hn
    have nonempty : ∃ d, coord u d ≠ 1 := by
      by_contra! h
      exact hn (coord.injective (by rw [zero]; exact funext h))
    obtain ⟨d,hd⟩ := nonempty
    exact ⟨d,fun b hb => (action b u).mp hb d hd⟩

theorem reduction (cop : p.Coprime q)
    (pa : ∀ x : A, x^p = 1) (qb : ∀ x : B, x^q = 1)
    (pa' : ∀ x : A', x^p = 1) (qb' : ∀ x : B', x^q = 1)
    (d : Diagonal φ I) (e : Diagonal ψ J)
    (w : Witness (A ⋊[φ] B) (A' ⋊[ψ] B') p q) :
    ∃ f : C ≃ C', ∀ b : B, b ≠ 1 → ∃ t : B', t ≠ 1 ∧ ∀ c, I c b ↔ J (f c) t := by
  obtain ⟨l,r,h⟩ := graph w (exponent ψ pa' qb') cop
  obtain ⟨f,hf⟩ := incidence (columns φ pa qb cop d) (columns ψ pa' qb' cop e) l r h
  refine ⟨f,?_⟩
  intro b hb
  have hn : (inr b : A ⋊[φ] B) ≠ 1 := fun k =>
    hb (inr_injective (k.trans (map_one _).symm))
  let y : Side (A ⋊[φ] B) q := ⟨inr b,by rw [← map_pow,qb,map_one],hn⟩
  refine ⟨(r y).val.right,?_,fun c => hf c y⟩
  intro ht
  have hq := (r y).property.1
  have hp : (r y).val ^ p = 1 := by
    rw [pure ψ _ ht, ← map_pow, pa', map_one]
  exact (r y).property.2 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
    (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp)
      (orderOf_dvd_of_pow_eq_one hq))))
end PowerIncidence
#print axioms PowerIncidence.reduction
