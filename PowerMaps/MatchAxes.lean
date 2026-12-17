import PowerMaps.PowerOrbits
import PowerMaps.Orient
import PowerMaps.Reconstruction
open SemidirectProduct GraphCount PowerIncidence
namespace GraphCount
variable {G H : Type} [Group G] [Group H] {p q : ℕ} {S : Set ℤ}

def trim (f : Axis G p ≃ Axis H p) (e : ∀ x, (f x).val = 1 ↔ x.val = 1) :
    Side G p ≃ Side H p where
  toFun x := ⟨(f ⟨x.val,x.property.1⟩).val,(f _).property,
    fun h => x.property.2 ((e _).mp h)⟩
  invFun y := ⟨(f.symm ⟨y.val,y.property.1⟩).val,(f.symm _).property,fun h => y.property.2
    (by simpa using (e _).mpr h)⟩
  left_inv x := Subtype.ext (congrArg (fun z : Axis G p => z.val) (f.symm_apply_apply ⟨x.val,x.property.1⟩))
  right_inv y := Subtype.ext (congrArg (fun z : Axis H p => z.val) (f.apply_symm_apply ⟨y.val,y.property.1⟩))

theorem atOne (f : Axis G p ≃ Axis H p) (hp : (p : ℤ) ∈ S)
    (h : ∀ x z, ∀ n ∈ S, z.val = x.val ^ n → (f z).val = (f x).val ^ n)
    (x : Axis G p) : (f x).val = 1 ↔ x.val = 1 := by
  let o : Axis G p := ⟨1,one_pow _⟩
  have a := h x o p hp (by rw [zpow_natCast,x.property])
  rw [zpow_natCast,(f x).property] at a
  exact ⟨fun b => congrArg Subtype.val (f.injective (Subtype.ext (b.trans a.symm))),
    fun b => (congrArg (fun t => (f t).val) (show x = o from Subtype.ext b)).trans a⟩

theorem axes (cop : p.Coprime q) (f : G ≃ H) (hf : ∀ x (n : ℤ), f (x^n) = f x ^ n) :
    ∃ l : Sides G H p q S, ∀ y, (l.val.2 y).val = f y.val := by
  have one : f 1 = 1 := by simpa using hf 1 0
  have nat (n : ℕ) (x : G) : f (x^n) = f x ^ n := by simpa using hf x n
  let r (n : ℕ) : Axis G n ≃ Axis H n := f.subtypeEquiv fun x => by
    rw [← nat,← one,f.injective.eq_iff]
  refine ⟨⟨(r p,r q),?_,fun x z n _ e => (congrArg f e).trans (hf x.val n),
    fun x z n _ e => (congrArg f e).trans (hf x.val n)⟩,fun _ => rfl⟩
  intro x y
  rw [joint cop x.property y.property,joint cop (r p x).property (r q y).property]
  change _ ↔ ∃ z : H, z^q = f x.val ∧ z^p = f y.val
  constructor
  · rintro ⟨z,h,k⟩
    exact ⟨f z,(nat q z).symm.trans (congrArg f h),(nat p z).symm.trans (congrArg f k)⟩
  · rintro ⟨z,h,k⟩
    obtain ⟨t,rfl⟩ := f.surjective z
    exact ⟨t,f.injective ((nat q t).trans h),f.injective ((nat p t).trans k)⟩
end GraphCount

namespace MarkerColumns
open RowCount
variable {q p : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)
  (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)

theorem expN (x : Normal q) : x^q = 1 :=
  Prod.ext (exponent q x.1) (Prod.ext (exponent q x.2.1) (exponent q x.2.2))
omit [Fact q.Prime] in
theorem expK (x : Kernel D K) : x^p = 1 := funext fun i => exponent p (x i)

abbrev Matches (φ : Normal q →* MulAut (Kernel D K)) (ψ : Normal q →* MulAut (Kernel E K))
    (p : ℕ) (S : Set ℤ) := Sides (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) p q S

def follows (l : Matches φ ψ p S) (z : Bool × Rows D E) :=
  ∀ c y, dot y.val.right c = 0 ↔ dot (l.val.2 y).val.right (orient z c) = 0

include cop faith a b hp hq in
theorem decode [Fintype E] (big : 3 < q) (small : Fintype.card E < q)
    (l : Matches φ ψ p S) : ∃ z, follows l z := by
  let X := trim l.val.1 (atOne l.val.1 hp l.property.2.1)
  let Y := trim l.val.2 (atOne l.val.2 hq l.property.2.2)
  obtain ⟨s,h⟩ := incidence (columns φ expK expN cop (diagonal faith a))
    (columns ψ expK expN cop (diagonal faith b)) X Y
    (fun x y => l.property.1 ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩)
  have lines : Lines s := by
    intro t ht
    let y : Side (Kernel D K ⋊[φ] Normal q) q := ⟨inr t,by rw [← map_pow,expN,map_one],
      fun e => ht (inr_injective (e.trans (map_one _).symm))⟩
    refine ⟨(Y y).val.right,?_,fun c => h c y⟩
    intro he
    have pure : (Y y).val = inl (Y y).val.left := SemidirectProduct.ext rfl he
    have k : (Y y).val ^ p = 1 := by rw [pure,← map_pow,expK,map_one]
    exact (Y y).property.2 (GraphCount.unique cop (k.trans (one_pow p).symm)
      ((Y y).property.1.trans (one_pow q).symm))
  obtain ⟨z,rfl⟩ := orientSur big small s lines
  refine ⟨z,fun c y => ?_⟩
  by_cases e : y.val = 1
  · rw [(atOne l.val.2 hq l.property.2.2 y).mpr e,e]
    have zero {T : Set (ZMod q)} (u : Col T) : dot 1 u = 0 := by cases u <;> simp [dot]
    exact iff_of_true (zero _) (zero _)
  exact h c ⟨y.val,y.property,e⟩
end MarkerColumns
#print axioms MarkerColumns.decode
