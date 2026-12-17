import PowerMaps.DegreeFormula
namespace MarkerColumns
open scoped Classical
open SemidirectProduct GraphCount PowerIncidence RowCount
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)

include cop faith a b in
theorem markerIndividual [Fintype D] [Fintype E] (u v : D) (r s : E)
    (ne : u ≠ v) (diff : r ≠ s) (eq : Fintype.card D = Fintype.card E) (n : ℤ) :
    ∃ e : (Kernel D K ⋊[φ] Normal q) ≃ (Kernel E K ⋊[ψ] Normal q),
      ∀ x, e (x^n) = e x ^ n := by
  let := finiteCol E
  let := Fintype.ofFinite (Col E)
  let := finiteCol D
  let := Fintype.ofFinite (Col D)
  have fin {Z : Set (ZMod q)} [Fintype (Col Z)] (t : Normal q →* MulAut (Kernel Z K)) :
      Finite (Kernel Z K ⋊[t] Normal q) :=
    Finite.of_injective (fun x => (x.left,x.right)) (fun _ _ h =>
      SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let := fin φ
  let := fin ψ
  apply Single.individual cop (PowerIncidence.exponent φ expK expN)
    (PowerIncidence.exponent ψ expK expN) _ _ n
  · intro t
    rw [leftHist u v ne cop faith a,leftHist r s diff cop faith b,eq]
  · intro t
    rw [rightHist u v ne cop faith a,rightHist r s diff cop faith b,eq]
end MarkerColumns
