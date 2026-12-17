import PowerMaps.WholeCount
namespace MarkerColumns
open scoped Classical
open SemidirectProduct GraphCount PowerIncidence RowCount
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)

noncomputable def W (D E : Set (ZMod q)) [Fintype (Col E)] (Q i j : ℕ) :=
  2*q*Nat.card (Transport D E) *
   (profileProduct (xKey (D := E)) (xWeight Q) i * profileProduct (yKey E) (yWeight E Q) j)

include cop faith a b in
theorem witnessPair [Fintype E] [Fintype (Col E)] (big : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ)
    (hu : (q : ZMod p) = u.val) (hv : (p : ZMod q) = v.val) :
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) {(p : ℤ),(q : ℤ)}) =
      W D E (Fintype.card K) (orderOf u) (orderOf v) ∧
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) Set.univ) =
      W D E (Fintype.card K) (p-1) (q-1) := by
  constructor
  · rw [wholeCount cop faith a b (by simp) (by simp) big small d e ne,pairUnits u hu,
      Set.pair_comm (p : ℤ) (q : ℤ),pairUnits v hv]
    rfl
  · rw [wholeCount cop faith a b (Set.mem_univ _) (Set.mem_univ _) big small d e ne,
      allUnits,allUnits]
    rfl
end MarkerColumns
#print axioms MarkerColumns.witnessPair
