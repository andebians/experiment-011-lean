import PowerMaps.LineSizes
import PowerMaps.RightCount
namespace MarkerColumns
open scoped Classical
open SemidirectProduct GraphCount PowerIncidence RowCount
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)
open OrbitCounts

def pack (q m : ℕ) (f : ℕ → ℕ) :=
  f q^2 * f m * f 3^(q*m) * f 2^(q*(q-m))

def total (q m : ℕ) (f : ℕ → ℕ) :=
  2*f q + f m + q*m*f 3 + q*(q-m)*f 2

def XY (q m Q i j : ℕ) :=
  let n := 2*q+m
  let r := Q^n - 1 - n*(Q-1) - total q m (many Q)
  (J i (Q-1)^n * (pack q m (fun s => J i (many Q s)) * J i r)) *
   (pack q m (fun s => J j ((q-1)*Q^(n-s))) * J j ((q-2)*(q-1)*Q^n))

theorem compressed (D E : Set (ZMod q)) [Fintype E] [Fintype (Col E)]
    (r s : E) (diff : r ≠ s) (Q i j : ℕ) (pos : 0 < Q) :
    W D E Q i j = 2*q*Nat.card (Transport D E)*XY q (Fintype.card E) Q i j := by
  have sum : (∑ l, many Q (len E l)) = total q (Fintype.card E) (many Q) := by
    simpa [total,smul_eq_mul] using sumBySize E (many Q)
  rw [W,leftCount r s diff Q pos,rightCount r s diff Q]
  unfold lost
  rw [sum,nCol,bySize E (fun s => J i (many Q s))]
  have rt := bySize E (fun s => J j ((q-1)*Q^(2*q+Fintype.card E-s)))
  unfold len at rt
  rw [rt]
  rfl

include cop faith a b in
theorem closedCount [Fintype E] [Fintype (Col E)] (big : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (r s : E) (diff : r ≠ s) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ)
    (hu : (q : ZMod p) = u.val) (hv : (p : ZMod q) = v.val) :
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) {(p : ℤ),(q : ℤ)}) =
      2*q*Nat.card (Transport D E)*XY q (Fintype.card E) (Fintype.card K) (orderOf u) (orderOf v) ∧
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) Set.univ) =
      2*q*Nat.card (Transport D E)*XY q (Fintype.card E) (Fintype.card K) (p-1) (q-1) := by
  obtain ⟨x,y⟩ := witnessPair cop faith a b big small d e ne u v hu hv
  exact ⟨x.trans (compressed D E r s diff _ _ _ Fintype.card_pos),
    y.trans (compressed D E r s diff _ _ _ Fintype.card_pos)⟩
end MarkerColumns
#print axioms MarkerColumns.closedCount
