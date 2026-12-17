import PowerMaps.OrbitCounts
namespace OrbitCounts
variable {X U : Type} [CommGroup U] [MulAction U X]

def J (d N : ℕ) := d^(N/d) * (N/d).factorial

theorem freeCount [Finite X] [Finite U] (free : ∀ x : X, Function.Injective fun u : U => u • x) :
    Nat.card {f : Equiv.Perm X // ∀ (u : U) x, f (u • x) = u • f x} =
      J (Nat.card U) (Nat.card X) := by
  classical
  let I := Quotient (MulAction.orbitRel U X)
  let : Fintype I := Fintype.ofFinite _
  let : Fintype U := Fintype.ofFinite _
  let m (t : I × U) := t.2 • t.1.out
  have orbit (i : I) (u : U) : (⟦m (i,u)⟧ : I) = i := by
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨u,rfl⟩))).trans
      (Quotient.out_eq i)
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      have eq := orbit i u
      rw [h,orbit] at eq
      subst j
      exact Prod.ext rfl (free _ h)
    · intro x
      let i : I := ⟦x⟧
      have rel : (MulAction.orbitRel U X) x i.out := Quotient.exact (Quotient.out_eq i).symm
      obtain ⟨u,h⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
      exact ⟨(i,u),h⟩
  let e := Equiv.ofBijective m bij
  have step (t : I × U) (u : U) : e (t.1,t.2*u) = u • e t := by
    change (t.2*u) • t.1.out = u • (t.2 • t.1.out)
    rw [mul_comm,mul_smul]
  have size : Nat.card X / Nat.card U = Fintype.card I := by
    rw [← Nat.card_congr e,Nat.card_prod,Nat.mul_div_cancel _ Nat.card_pos,Nat.card_eq_fintype_card]
  unfold J
  rw [size,Nat.card_eq_fintype_card (α := U),← count]
  symm
  apply Nat.card_congr
  refine (Equiv.permCongr e).subtypeEquiv ?_
  intro f
  constructor
  · intro h u x
    obtain ⟨t,rfl⟩ := e.surjective x
    rw [← step]
    change e (f (e.symm (e _))) = u • e (f (e.symm (e _)))
    rw [e.symm_apply_apply,e.symm_apply_apply,h,step]
  · intro h i x u
    have a := h u (e (i,x))
    rw [← step] at a
    change e (f (e.symm (e (i,x*u)))) = u • e (f (e.symm (e (i,x)))) at a
    rw [e.symm_apply_apply,e.symm_apply_apply,← step] at a
    exact e.injective a
end OrbitCounts
#print axioms OrbitCounts.freeCount
