import PowerMaps.FreeMatch
namespace Single
open GraphCount
open scoped Classical
variable {X Y G H T : Type} [Group G] [Group H] [Finite X] [Finite Y]

theorem graded (f : X → T) (g : Y → T) (δ : T → ℕ) (v : X → G) (w : Y → H)
    (L : ∀ t, Layer {x // f x = t} G (δ t)) (M : ∀ t, Layer {y // g y = t} H (δ t))
    (lv : ∀ t x, (L t).val x = v x.val) (mw : ∀ t y, (M t).val y = w y.val)
    (cards : ∀ t, Nat.card {x // f x = t} = Nat.card {y // g y = t}) :
    ∃ e : X ≃ Y, (∀ x, g (e x) = f x) ∧
      ∀ x y (n : ℤ), IsUnit (n : ZMod (δ (f x))) → f y = f x → v y = v x ^ n →
        w (e y) = w (e x) ^ n := by
  choose a ha using fun t => layerMatch (L t) (M t) (cards t)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv g))
  have eq (x : X) (t : T) (h : f x = t) : e x = (a t ⟨x,h⟩).val := by subst t; rfl
  refine ⟨e,fun x => (a (f x) ⟨x,rfl⟩).property,fun x y n hn h z => ?_⟩
  have u := ha (f x) ⟨x,rfl⟩ ⟨y,h⟩ n hn (by rw [lv,lv]; exact z)
  rw [mw,mw] at u
  rw [eq y _ h,eq x _ rfl]
  exact u

theorem powOrder (x : G) (n : ℤ) (u : IsUnit (n : ZMod (orderOf x))) :
    orderOf (x^n) = orderOf x := by
  obtain ⟨v,h⟩ := u
  have rev : (x^n)^((v⁻¹).val.cast : ℤ) = x := by
    rw [← zpow_mul]
    conv => rhs; rw [← zpow_one x]
    rw [zpow_eq_zpow_iff_modEq,← ZMod.intCast_eq_intCast_iff,Int.cast_mul,← h,
      ZMod.intCast_zmod_cast,Int.cast_one,Units.mul_inv]
  have sub (a : G) (k : ℤ) : orderOf (a^k) ∣ orderOf a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow]
  exact Nat.dvd_antisymm (sub x n) (by simpa only [rev] using sub (x^n) ((v⁻¹).val.cast : ℤ))

noncomputable def ordLayer (G : Type) [Group G] (t : ℕ) :
    Layer {x : G // orderOf x = t} G t where
  val := Subtype.val
  inj := Subtype.val_injective
  ord := Subtype.property
  stable x n u := ⟨⟨x.val^n,(powOrder x.val n (by rwa [x.property])).trans x.property⟩,rfl⟩

variable {p q : ℕ} [pr : Fact p.Prime]
abbrev Neigh (q : ℕ) (x : Axis G p) := {y : Axis G q // Commute x.val y.val}
noncomputable def profile (q : ℕ) (x : Axis G p) := (orderOf x.val,Nat.card (Neigh q x))

theorem sameProfile (q : ℕ) (x y : Axis G p) (n : ℤ) (hn : IsUnit (n : ZMod (orderOf x.val)))
    (e : y.val = x.val^n) : profile q y = profile q x := by
  by_cases h : x.val = 1
  · have : y = x := Subtype.ext (by rw [e,h,one_zpow])
    rw [this]
  have ord := orderOf_eq_prime x.property h
  rw [ord] at hn
  have nd : ¬ (p : ℤ) ∣ n := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hn.ne_zero
  have a := congrArg (fun z : Labels G p q => z.val.2) (invariant pr.out x y n nd e)
  have b : Neigh q y ≃ Neigh q x :=
    (Equiv.refl _).subtypeEquiv (fun z => Set.ext_iff.mp a z)
  exact Prod.ext (by change orderOf y.val = orderOf x.val; rw [e,powOrder _ _ (by rwa [ord])]) (Nat.card_congr b)

noncomputable def axisLayer (G : Type) [Group G] (p q : ℕ) [Fact p.Prime] (t : ℕ × ℕ) :
    Layer {x : Axis G p // profile q x = t} G t.1 where
  val x := x.val.val
  inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  ord x := congrArg Prod.fst x.property
  stable x n u := by
    let y : Axis G p := ⟨x.val.val^n,by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,x.val.property,one_zpow]⟩
    have o : orderOf x.val.val = t.1 := congrArg Prod.fst x.property
    exact ⟨⟨y,(sameProfile q x.val y n (by rwa [o]) rfl).trans x.property⟩,rfl⟩

def Hist (G H : Type) [Group G] [Group H] (p q : ℕ) :=
  ∀ t, Nat.card {x : Axis G p // profile q x = t} = Nat.card {y : Axis H p // profile q y = t}

variable [Finite G] [Finite H]
theorem axisMatch (hist : Hist G H p q) :
    ∃ e : Axis G p ≃ Axis H p, (∀ x, profile q (e x) = profile q x) ∧
      ∀ x y (n : ℤ), y.val = x.val^n → (e y).val = (e x).val^n := by
  obtain ⟨e,a,b⟩ := graded (profile q) (profile q) Prod.fst Subtype.val Subtype.val
    (axisLayer G p q) (axisLayer H p q) (fun _ _ => rfl) (fun _ _ => rfl) hist
  have ord (x) : orderOf (e x).val = orderOf x.val := congrArg Prod.fst (a x)
  refine ⟨e,a,fun x y n h => ?_⟩
  by_cases z : y.val = 1
  · have i : (e y).val = 1 := orderOf_eq_one_iff.mp (by rw [ord,z,orderOf_one])
    rw [i,eq_comm,← orderOf_dvd_iff_zpow_eq_one,ord,orderOf_dvd_iff_zpow_eq_one,← h,z]
  have ne : x.val ≠ 1 := fun w => z (by rw [h,w,one_zpow])
  have u : IsUnit (n : ZMod (orderOf x.val)) := by
    rw [orderOf_eq_prime x.property ne,isUnit_iff_ne_zero,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨k,rfl⟩
    exact z (by rw [h,zpow_mul,zpow_natCast,x.property,one_zpow])
  exact b x y n u (sameProfile q x y n u h) h
end Single
