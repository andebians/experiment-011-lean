import PowerMaps.MatchAxes
namespace MarkerColumns
open SemidirectProduct GraphCount PowerIncidence RowCount Multiplicative
variable {q p : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)
  (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)

include faith a in
theorem supported (y : Normal q) (u : Kernel D K) :
    φ y u = u ↔ ∀ c, u c ≠ 1 → dot y c = 0 := by
  constructor
  · intro h c hc
    have eq := a y u c
    rw [h] at eq
    exact (faith _).mp ((mul_eq_right₀ (show (u c).toAdd ≠ 0 from
      fun e => hc (toAdd.injective e))).mp eq.symm)
  · intro h
    funext c
    apply toAdd.injective
    rw [a]
    by_cases z : u c = 1
    · simp [z]
    · rw [(faith _).mpr (h c z),one_mul]

include faith a cop in
theorem rightTwin (x y : Axis (Kernel D K ⋊[φ] Normal q) q) :
    (∀ z : Axis (Kernel D K ⋊[φ] Normal q) p, Commute z.val x.val ↔ Commute z.val y.val) ↔
      (∀ c : Col D, dot x.val.right c = 0 ↔ dot y.val.right c = 0) := by
  constructor
  · intro h c
    obtain ⟨u,_,e⟩ := (diagonal faith a).axis c
    have t := h ⟨inl u,by rw [← map_pow,expK,map_one]⟩
    change Commute (inl u) x.val ↔ Commute (inl u) y.val at t
    rwa [adjacent,adjacent,e,e] at t
  · intro h z
    by_cases hz : z.val = 1
    · simp [hz]
    have t : z.val = inl z.val.left := leftPure φ expN cop ⟨z.val,z.property,hz⟩
    rw [t,adjacent,adjacent,supported faith a,supported faith a]
    exact forall_congr' fun i => imp_congr_right fun _ => h i

include cop faith b hp hq in
theorem sigIff {l r : Matches φ ψ p S} {z w : Bool × Rows D E}
    (hl : follows l z) (hr : follows r w) : signature l = signature r ↔ z = w := by
  constructor
  · intro sig
    apply orientInj
    apply Equiv.ext
    intro c
    by_contra ne
    obtain ⟨t,_,yes,no⟩ := separates _ _ ne
    let v : Axis (Kernel E K ⋊[ψ] Normal q) q := ⟨inr t,by rw [← map_pow,expN,map_one]⟩
    obtain ⟨y,hy⟩ := l.val.2.surjective v
    have eq : label p (l.val.2 y) = label p (r.val.2 y) := congrFun (congrArg Prod.snd sig) y
    have same := (rightTwin cop faith b (l.val.2 y) (r.val.2 y)).mp (by
      intro x
      have u : Commute (l.val.2 y).val x.val ↔ Commute (r.val.2 y).val x.val :=
        Set.ext_iff.mp (congrArg Prod.snd eq) x
      exact ⟨fun h => (u.mp h.symm).symm,fun h => (u.mpr h.symm).symm⟩)
    have k := (hl c y).mpr (by rw [hy]; exact yes)
    have e := (same (orient w c)).mpr ((hr c y).mp k)
    rw [hy] at e
    exact no e
  · rintro rfl
    have same (y) (x) : Commute (x : Axis (Kernel E K ⋊[ψ] Normal q) p).val (l.val.2 y).val ↔
        Commute x.val (r.val.2 y).val := by
      apply (rightTwin cop faith b _ _).mpr
      intro i
      obtain ⟨c,rfl⟩ := (orient z).surjective i
      exact (hl c y).symm.trans (hr c y)
    apply Prod.ext
    · apply funext
      intro x
      apply Prod.ext
      · exact propext ((atOne _ hp l.property.2.1 x).trans (atOne _ hp r.property.2.1 x).symm)
      · apply Set.ext
        intro v
        obtain ⟨y,rfl⟩ := l.val.2.surjective v
        exact (l.property.1 x y).symm.trans ((r.property.1 x y).trans (same y _).symm)
    · apply funext
      intro y
      apply Prod.ext
      · exact propext ((atOne _ hq l.property.2.2 y).trans (atOne _ hq r.property.2.2 y).symm)
      · exact Set.ext fun x => ⟨fun h => ((same y x).mp (Commute.symm h)).symm,
          fun h => ((same y x).mpr (Commute.symm h)).symm⟩
end MarkerColumns
#print axioms MarkerColumns.sigIff
