import PowerMaps.AffineIso
namespace MarkerColumns
open Multiplicative SemidirectProduct
variable {q : ℕ} [hq : Fact q.Prime] {K : Type} [Field K]
theorem root [Fintype K] (h : q ∣ Fintype.card K - 1) :
    ∃ χ : ZMod q → K, (∀ x, χ x = 1 ↔ x = 0) ∧ ∀ x y, χ (x+y) = χ x * χ y := by
  obtain ⟨g,e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card] at e
  obtain ⟨k,hk⟩ := h
  rw [hk] at e
  have kn : k ≠ 0 := by
    intro he
    rw [he,mul_zero] at e
    exact (orderOf_pos g).ne' e
  let z := g^k
  have ord : orderOf z = q := by
    unfold z
    rw [orderOf_pow_of_dvd kn (by rw [e]; exact dvd_mul_left _ _),e,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero kn)]
  refine ⟨fun x => (↑(z^x.val) : K),fun x => ?_,fun x y => ?_⟩
  · change (↑(z^x.val) : K) = ↑(1 : Kˣ) ↔ _
    rw [Units.val_inj,← orderOf_dvd_iff_pow_eq_one,ord,← ZMod.val_eq_zero x]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h x.val_lt,fun h => h ▸ dvd_zero q⟩
  · dsimp only; rw [ZMod.val_add,show z ^ ((x.val + y.val) % q) = z ^ (x.val + y.val) by
      simpa [ord] using pow_mod_orderOf z (x.val+y.val),pow_add,Units.val_mul]

theorem realize (D : Set (ZMod q)) (χ : ZMod q → K) (one : ∀ x, χ x = 1 ↔ x = 0)
    (add : ∀ x y, χ (x+y) = χ x * χ y) :
    ∃ φ : Normal q →* MulAut (Kernel D K), Acts χ φ := by
  have zero := (one 0).mpr rfl
  let T (b : Normal q) (u : Kernel D K) : Kernel D K := fun c => ofAdd (χ (dot b c) * (u c).toAdd)
  have idT (u : Kernel D K) : T 1 u = u := by
    funext c
    cases c <;> simp [T,dot,zero]
  have mulT (b d : Normal q) (u : Kernel D K) : T (b*d) u = T b (T d u) := by
    funext c
    have law : dot (b*d) c = dot b c + dot d c := by
      cases c <;> simp [dot,mul_add] <;> abel
    simp [T,law,add,mul_assoc]
  let M (b : Normal q) : MulAut (Kernel D K) :=
    { toFun := T b, invFun := T b⁻¹
      left_inv := fun u => by rw [← mulT,inv_mul_cancel,idT]
      right_inv := fun u => by rw [← mulT,mul_inv_cancel,idT]
      map_mul' := fun x y => by funext c; simp [T,mul_add] }
  refine ⟨⟨⟨M,?_⟩,?_⟩,fun _ _ _ => rfl⟩
  · exact MulEquiv.ext idT
  · exact fun b d => MulEquiv.ext (mulT b d)

theorem family (D E : Set (ZMod q)) [Fintype K] (h : q ∣ Fintype.card K - 1) :
    ∃ (χ : ZMod q → K) (φ : Normal q →* MulAut (Kernel D K)) (ψ : Normal q →* MulAut (Kernel E K)),
      (∀ x, χ x = 1 ↔ x = 0) ∧ Acts χ φ ∧ Acts χ ψ := by
  obtain ⟨χ,faith,add⟩ := root h
  obtain ⟨φ,u⟩ := realize D χ faith add
  obtain ⟨ψ,v⟩ := realize E χ faith add
  exact ⟨χ,φ,ψ,faith,u,v⟩
end MarkerColumns
#print axioms MarkerColumns.family
