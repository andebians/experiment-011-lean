import PowerMaps.PowerOrbits
namespace Single
open GraphCount
variable {X Y U : Type} [CommGroup U] [MulAction U X] [MulAction U Y]

private theorem coords (free : ∀ x : X, Function.Injective fun u : U => u • x) :
    ∃ e : (Quotient (MulAction.orbitRel U X) × U) ≃ X,
      ∀ t u, e (t.1,t.2*u) = u • e t := by
  classical
  let I := Quotient (MulAction.orbitRel U X)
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
  exact ⟨e,step⟩

theorem matchFree [Finite X] [Finite Y]
    (fx : ∀ x : X, Function.Injective fun u : U => u • x)
    (fy : ∀ y : Y, Function.Injective fun u : U => u • y)
    (card : Nat.card X = Nat.card Y) :
    ∃ e : X ≃ Y, ∀ u : U, ∀ x, e (u • x) = u • e x := by
  classical
  by_cases hx : Nonempty X
  · let := Finite.of_injective _ (fx hx.some)
    obtain ⟨a,ha⟩ := coords fx
    obtain ⟨b,hb⟩ := coords fy
    rw [← Nat.card_congr a,← Nat.card_congr b,Nat.card_prod,Nat.card_prod] at card
    obtain ⟨v⟩ := Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_right Nat.card_pos card)
    let e := a.symm.trans ((v.prodCongr (Equiv.refl U)).trans b)
    refine ⟨e,fun u x => ?_⟩
    obtain ⟨t,rfl⟩ := a.surjective x
    rw [← ha]
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
    exact hb (v t.1,t.2) u
  · obtain ⟨e⟩ := Finite.card_eq.mp card
    exact ⟨e,fun _ x => (hx ⟨x⟩).elim⟩

variable {G H T : Type} [Group G] [Group H]
structure Layer (X G : Type) [Group G] (d : ℕ) where
  val : X → G
  inj : Function.Injective val
  ord : ∀ x, orderOf (val x) = d
  stable : ∀ x (n : ℤ), IsUnit (n : ZMod d) → ∃ y, val y = val x ^ n

variable {d : ℕ}
noncomputable def Layer.act (L : Layer X G d) (u : (ZMod d)ˣ) (x : X) :=
  (L.stable x (u.val.cast : ℤ) (by rw [ZMod.intCast_zmod_cast]; exact u.isUnit)).choose

theorem Layer.eval (L : Layer X G d) (u : (ZMod d)ˣ) (x : X) (n : ℤ)
    (h : (n : ZMod d) = u.val) : L.val (L.act u x) = L.val x ^ n := by
  have e := (L.stable x (u.val.cast : ℤ) (by rw [ZMod.intCast_zmod_cast]; exact u.isUnit)).choose_spec
  refine e.trans ?_
  rw [zpow_eq_zpow_iff_modEq,L.ord,← ZMod.intCast_eq_intCast_iff,h,ZMod.intCast_zmod_cast]

@[instance_reducible] noncomputable def Layer.action (L : Layer X G d) : MulAction (ZMod d)ˣ X where
  smul := L.act
  one_smul x := L.inj ((L.eval 1 x 1 (by simp)).trans (zpow_one _))
  mul_smul u v x := by
    apply L.inj
    change L.val (L.act (u*v) x) = L.val (L.act u (L.act v x))
    rw [L.eval (u*v) x ((v.val.cast : ℤ)*u.val.cast)
      (by rw [Int.cast_mul,ZMod.intCast_zmod_cast,ZMod.intCast_zmod_cast,mul_comm]; rfl),
      L.eval u _ _ (ZMod.intCast_zmod_cast _),L.eval v _ _ (ZMod.intCast_zmod_cast _),zpow_mul]

theorem Layer.free (L : Layer X G d) (x : X) : Function.Injective fun u => L.act u x := by
  intro u v h
  have e := congrArg L.val h
  change L.val (L.act u x) = L.val (L.act v x) at e
  rw [L.eval u _ _ (ZMod.intCast_zmod_cast _),L.eval v _ _ (ZMod.intCast_zmod_cast _),
    zpow_eq_zpow_iff_modEq,L.ord,← ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_zmod_cast,ZMod.intCast_zmod_cast] at e
  exact Units.ext e

theorem layerMatch [Finite X] [Finite Y] (L : Layer X G d) (M : Layer Y H d)
    (h : Nat.card X = Nat.card Y) :
    ∃ e : X ≃ Y, ∀ x y (n : ℤ), IsUnit (n : ZMod d) → L.val y = L.val x ^ n →
      M.val (e y) = M.val (e x) ^ n := by
  let _ := L.action
  let _ := M.action
  obtain ⟨e,he⟩ := matchFree (U := (ZMod d)ˣ) L.free M.free h
  refine ⟨e,fun x y n hn eq => ?_⟩
  obtain ⟨u,hu⟩ := hn
  have z : y = u • x := L.inj (eq.trans (L.eval u x n hu.symm).symm)
  rw [z,he]
  exact M.eval u _ n hu.symm
end Single
