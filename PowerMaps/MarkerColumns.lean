import PowerMaps.DiagonalReduction
open SemidirectProduct Multiplicative
namespace MarkerColumns
variable {q p : ℕ} [Fact q.Prime] {K : Type} [Field K]
inductive Col (D : Set (ZMod q)) where
  | X (i : ZMod q)
  | Y (i : ZMod q)
  | Z (d : D)
open Col
abbrev Normal (q : ℕ) := Multiplicative (ZMod q) × Multiplicative (ZMod q) × Multiplicative (ZMod q)
abbrev Kernel (D : Set (ZMod q)) (K : Type) := Col D → Multiplicative K
variable {D E : Set (ZMod q)}
def dot (b : Normal q) : Col D → ZMod q
  | X i => b.1.toAdd + i*b.2.2.toAdd
  | Y i => b.2.1.toAdd + i*b.2.2.toAdd
  | Z d => -b.1.toAdd + b.2.1.toAdd + d.val*b.2.2.toAdd

def normal (x y z : ZMod q) : Normal q := (ofAdd x,ofAdd y,ofAdd z)

theorem separates (c d : Col D) (ne : c ≠ d) :
    ∃ b : Normal q, b ≠ 1 ∧ dot b c = 0 ∧ dot b d ≠ 0 := by
  have go (x y z : ZMod q) (h : dot (normal x y z) c = 0)
      (k : dot (normal x y z) d ≠ 0) : ∃ b : Normal q, b ≠ 1 ∧ dot b c = 0 ∧ dot b d ≠ 0 := by
    refine ⟨normal x y z,fun eq => k ?_,h,k⟩
    rw [eq]
    cases d <;> simp [dot]
  cases c with
  | X i =>
    cases d with
    | X j =>
      apply go (-i) 0 1 <;> simp [normal,dot]
      intro h; apply ne; congr 1; linear_combination -h
    | Y j => apply go 0 1 0 <;> simp [normal,dot]
    | Z j => apply go 0 1 0 <;> simp [normal,dot]
  | Y i =>
    cases d with
    | X j => apply go 1 0 0 <;> simp [normal,dot]
    | Y j =>
      apply go 0 (-i) 1 <;> simp [normal,dot]
      intro h; apply ne; congr 1; linear_combination -h
    | Z j => apply go 1 0 0 <;> simp [normal,dot]
  | Z i =>
    cases d with
    | X j => apply go 1 1 0 <;> simp [normal,dot]
    | Y j => apply go 1 1 0 <;> simp [normal,dot]
    | Z j =>
      apply go 0 (-i.val) 1 <;> simp [normal,dot]
      intro h; apply ne; congr 1; apply Subtype.ext; linear_combination -h

def Acts (χ : ZMod q → K) (φ : Normal q →* MulAut (Kernel D K)) :=
  ∀ b u c, (φ b u c).toAdd = χ (dot b c) * (u c).toAdd

theorem diagonal {χ : ZMod q → K} (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal q →* MulAut (Kernel D K)} (act : Acts χ φ) :
    PowerIncidence.Diagonal φ (fun (c : Col D) b => dot b c = 0) := by
  apply PowerIncidence.fromCoordinates (Equiv.refl (Kernel D K)) rfl _ separates
  intro b u
  constructor
  · intro h c hc
    have eq := act b u c
    rw [h] at eq
    exact (faith _).mp ((mul_eq_right₀ (show (u c).toAdd ≠ 0 from
      fun e => hc (toAdd.injective e))).mp eq.symm)
  · intro h
    funext c
    apply toAdd.injective
    rw [act]
    by_cases z : u c = 1
    · simp [z]
    · rw [(faith _).mpr (h c z),one_mul]

theorem exponent {F : Type} [Field F] (r : ℕ) [CharP F r] (x : Multiplicative F) :
    x^r = 1 := by
  apply toAdd.injective
  change r • x.toAdd = 0
  rw [nsmul_eq_mul,CharP.cast_eq_zero F r,zero_mul]

theorem reduce [CharP K p] (cop : p.Coprime q) {χ : ZMod q → K}
    (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (a : Acts χ φ) (a' : Acts χ ψ)
    (w : PowerIncidence.Witness (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) p q) :
    ∃ f : Col D ≃ Col E, ∀ b : Normal q, b ≠ 1 →
      ∃ t : Normal q, t ≠ 1 ∧ ∀ c, dot b c = 0 ↔ dot t (f c) = 0 := by
  have right (b : Normal q) : b^q = 1 :=
    Prod.ext (exponent q b.1) (Prod.ext (exponent q b.2.1) (exponent q b.2.2))
  exact PowerIncidence.reduction cop (fun x => funext fun c => exponent p (x c)) right
    (fun x => funext fun c => exponent p (x c)) right (diagonal faith a) (diagonal faith a') w
end MarkerColumns
#print axioms MarkerColumns.reduce
