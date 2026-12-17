import PowerMaps.MarkerFibres
namespace MarkerColumns
open scoped Classical
open SemidirectProduct GraphCount PowerIncidence RowCount
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)
  (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)

def xKey (s : Set (Col D)) : Prop × Set (Normal q) :=
  (s = ∅,{y | ∀ i ∈ s, dot y i = 0})
def yKey (D : Set (ZMod q)) (y : Normal q) : Prop × Set (Col D) :=
  (y = 1,{i | dot y i = 0})

omit [Fact p.Prime] [Fintype K] [CharP K p] in
include cop in
theorem xFlag [Fintype (Col D)] (x : Axis (Kernel D K ⋊[φ] Normal q) p) : (xKey (mask x)).1 = (x.val = 1) := by
  apply propext
  change mask x = ∅ ↔ _
  constructor
  · intro h
    have l : x.val.left = 1 := by
      funext i
      by_contra ne
      have m : i ∈ mask x := ne
      rw [h] at m
      exact m
    rw [pureX cop x,l,map_one]
  · intro e
    simp [mask,e]

omit [Fact p.Prime] [Fintype K] in
include cop in
theorem yFlag (x : Axis (Kernel D K ⋊[φ] Normal q) q) : (yKey D x.val.right).1 = (x.val = 1) := by
  apply propext
  change x.val.right = 1 ↔ _
  constructor
  · intro he
    have t : x.val = inl x.val.left := SemidirectProduct.ext rfl he
    apply GraphCount.unique cop
    · rw [t,← map_pow,expK,one_pow,map_one]
    · rw [x.property,one_pow]
  · intro h
    rw [h]; rfl

include cop faith a b hp hq in
theorem wholeCount [Fintype E] [Fintype (Col E)] (big : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) :
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) S) =
     2*q*Nat.card (Transport D E) *
       (profileProduct (xKey (D := E)) (xWeight (Fintype.card K)) (Nat.card (unitsFor p S)) *
        profileProduct (yKey E) (yWeight E (Fintype.card K)) (Nat.card (unitsFor q S))) := by
  let := finiteCol D
  let := Fintype.ofFinite (Col D)
  have fin {Z : Set (ZMod q)} [Fintype (Col Z)] (t : Normal q →* MulAut (Kernel Z K)) :
      Finite (Kernel Z K ⋊[t] Normal q) :=
    Finite.of_injective (fun x => (x.left,x.right)) (fun _ _ h =>
      SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let := fin φ
  let := fin ψ
  let H := Kernel E K ⋊[ψ] Normal q
  let := Fintype.ofFinite (Labels (Kernel E K ⋊[ψ] Normal q) p q)
  let := Fintype.ofFinite (Labels (Kernel E K ⋊[ψ] Normal q) q p)
  rw [witnesses cop hp hq (PowerIncidence.exponent φ expK expN)
    (PowerIncidence.exponent ψ expK expN),countSignatures cop faith a b hp hq big small d e ne]
  congr 1
  apply congrArg₂ (· * ·)
  · apply profileCount mask xKey _ (xSize cop) _ (xFlag cop)
    intro x y
    have h (v : Axis H p) (w : Axis H q) :
        Commute v.val w.val ↔ w.val.right ∈ (xKey (mask v)).2 := by
      rw [pureX cop v,adjacent,supported faith b]
      rfl
    rw [Prod.ext_iff,Prod.ext_iff]
    change (_ ∧ _) ↔ ((xKey (mask x)).1 = (xKey (mask y)).1 ∧ _)
    rw [xFlag cop,xFlag cop]
    apply and_congr_right
    intro _
    rw [Set.ext_iff,Set.ext_iff]
    constructor
    · intro l t
      let w : Axis H q := ⟨inr t,by rw [← map_pow,expN,map_one]⟩
      exact (h x w).symm.trans ((l w).trans (h y w))
    · exact fun l w => (h x w).trans ((l _).trans (h y w).symm)
  · apply profileCount (fun x => x.val.right) (yKey E) _ (ySize cop faith b) _ (yFlag cop)
    intro x y
    rw [Prod.ext_iff,Prod.ext_iff,yFlag cop,yFlag cop]
    apply and_congr_right
    intro _
    rw [Set.ext_iff,Set.ext_iff]
    refine Iff.trans ?_ (rightTwin cop faith b x y)
    apply forall_congr'
    intro z
    change (Commute x.val z.val ↔ Commute y.val z.val) ↔ _
    exact iff_congr ⟨Commute.symm,Commute.symm⟩ ⟨Commute.symm,Commute.symm⟩
end MarkerColumns
#print axioms MarkerColumns.wholeCount
