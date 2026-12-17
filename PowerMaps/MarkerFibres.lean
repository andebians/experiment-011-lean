import PowerMaps.ProfileProduct
import PowerMaps.Fibres
namespace MarkerColumns
open scoped Classical
open SemidirectProduct GraphCount PowerIncidence RowCount
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)
  (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)
open Reconstruction
variable [Fintype (Col D)]

def mask (x : Axis (Kernel D K ⋊[φ] Normal q) p) : Set (Col D) := {i | x.val.left i ≠ 1}
noncomputable def xWeight (Q : ℕ) (s : Set (Col D)) := ∏ i, if i ∈ s then Q-1 else 1
noncomputable def yWeight (D : Set (ZMod q)) [Fintype (Col D)] (Q : ℕ) (y : Normal q) :=
  ∏ i : Col D, if dot y i = 0 then 1 else Q

omit [Fact p.Prime] [Fintype K] [CharP K p] in
include cop in
theorem pureX (x : Axis (Kernel D K ⋊[φ] Normal q) p) : x.val = inl x.val.left := by
  by_cases h : x.val = 1
  · rw [h]; exact (map_one _).symm
  exact leftPure φ expN cop ⟨x.val,x.property,h⟩

omit [Fact p.Prime] in
include cop in
theorem xSize (s : Set (Col D)) :
    Nat.card {x : Axis (Kernel D K ⋊[φ] Normal q) p // mask x = s} = xWeight (Fintype.card K) s := by
  let V (i : Col D) := {k : Multiplicative K // (k ≠ 1 ↔ i ∈ s)}
  let e : {x : Axis (Kernel D K ⋊[φ] Normal q) p // mask x = s} ≃ (∀ i, V i) :=
    { toFun := fun x i => ⟨x.val.val.left i,Set.ext_iff.mp x.property i⟩
      invFun := fun v => ⟨⟨inl (fun i => (v i).val),by rw [← map_pow,expK,map_one]⟩,
        Set.ext fun i => (v i).property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (pureX cop x.val).symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp [V,h,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  · simp [V,h]

include cop faith a in
theorem ySize (y : Normal q) :
    Nat.card {x : Axis (Kernel D K ⋊[φ] Normal q) q // x.val.right = y} =
      yWeight D (Fintype.card K) y := by
  let V (i : Col D) := {k : Multiplicative K // dot y i = 0 → k = 1}
  let f (u : ∀ i, V i) : {x : Axis (Kernel D K ⋊[φ] Normal q) q // x.val.right = y} :=
    ⟨⟨liftAt φ y (fun i => (u i).val),by
      rw [liftPower,expN]
      simp [liftAt,point,delta]⟩,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v h
      have eq := (supported faith a _ _).mp ((sameLift φ y (fun i => (u i).val)
        (fun i => (v i).val)).mp (congrArg (fun x => x.val.val) h))
      funext i
      apply Subtype.ext
      by_contra ne
      have z := eq i (fun e => ne (div_eq_one.mp e))
      exact ne (((u i).property z).trans ((v i).property z).symm)
    · rintro ⟨x,hx⟩
      have hy : x.val ^ Fintype.card (Normal q) = 1 := by
        simp only [Normal,Fintype.card_prod,Fintype.card_multiplicative,ZMod.card,pow_mul,x.property,one_pow]
      obtain ⟨u,hu⟩ := allLifts φ (orders cop D) x.val hy
      rw [hx] at hu
      let v (i : Col D) : V i := ⟨if dot y i = 0 then 1 else u i,fun h => by simp [h]⟩
      refine ⟨v,Subtype.ext (Subtype.ext (Eq.trans ?_ hu))⟩
      apply (sameLift φ y (fun i => (v i).val) u).mpr
      rw [supported faith a]
      intro i hi
      by_contra ne
      exact hi (by simp [v,ne])
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : dot y i = 0 <;> simp [V,h,Nat.card_eq_fintype_card]
end MarkerColumns
