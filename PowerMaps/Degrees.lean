import PowerMaps.Pencil
namespace MarkerColumns
open GraphCount Single Col Line SemidirectProduct PowerIncidence
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)
  [Fintype D] [Fintype (Col D)] (Q : ℕ)

theorem sumLen (f : ℕ → ℕ) :
    (∑ l, f (len D l)) = total q (Fintype.card D) f := by
  simpa [total,smul_eq_mul] using sumBySize D f

noncomputable def xDegree (D : Set (ZMod q)) [Fintype D] (Q : ℕ) (i : LX D) : ℕ :=
  let m := Fintype.card D
  let n := 2*q+m
  let w := weightAt q Q n
  match i with
  | .inl _ => 1 + (total q m w + isolated q Q n)
  | .inr (.inl c) => 1 + pencil q m w (isZ D c)
  | .inr (.inr (.inl l)) => 1 + w (sizes D l)
  | .inr (.inr (.inr _)) => 1

include ne in
theorem evalX (s : Set (Col D)) (i : LX D) (h : xKey s = xName D i) : degX Q s = xDegree D Q i := by
  rcases i with _|c|l|_
  · have e : s = ∅ := by simpa [xKey,xName] using congrArg Prod.fst h
    rw [e,degXS u v ne,nCol]
    simp only [Set.empty_subset,↓reduceIte]
    rw [sumLen]
    rfl
  · have e := (pin c).mp h
    rw [e,degXS u v ne,nCol]
    simp only [Set.singleton_subset_iff,Set.singleton_ne_empty,↓reduceIte,add_zero]
    rw [penSum]
    rfl
  · obtain ⟨sub,c,a,d,b,n⟩ := (lineKey u v ne l s).mp h
    have z (k : Line q) : s ⊆ onLine D k ↔ k = l :=
      ⟨fun t => (throughEq k c d n (t a) (t b)).symm.trans (throughEq l c d n (sub a) (sub b)),
        fun e => e.symm ▸ sub⟩
    rw [degXS u v ne,nCol]
    simp [z,(Set.nonempty_of_mem a).ne_empty,sizeLine,xDegree]
  · change xKey s = (False,{1}) at h
    rw [degX]
    have z (y : Normal q) : y ∈ (xKey s).2 ↔ y = 1 := by rw [h]; rfl
    have f (c : Col D) : dot (1 : Normal q) c = 0 := by cases c <;> simp [dot]
    simp [z,mul_ite,xDegree,yWeight,f]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {χ : ZMod q → K} {φ : Normal q →* MulAut (Kernel D K)}
  [Finite (Kernel D K ⋊[φ] Normal q)] (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ)

include cop faith a ne in
theorem leftDegree (i : LX D) (x : Axis (Kernel D K ⋊[φ] Normal q) p)
    (h : xKey (mask x) = xName D i) :
    Nat.card (Neigh q x) = xDegree D (Fintype.card K) i := by
  rw [← evalX u v ne _ _ _ h]
  apply countFibres (fun y : Axis (Kernel D K ⋊[φ] Normal q) q => y.val.right)
    _ (ySize cop faith a) _ (fun b => b ∈ (xKey (mask x)).2)
  intro y
  change Commute x.val y.val ↔ _
  rw [pureX cop x,adjacent,supported faith a]
  rfl

include cop faith a in
omit [Fintype D] [Fact p.Prime] in
theorem rightDegree (i : LY q) (x : Axis (Kernel D K ⋊[φ] Normal q) q)
    (h : yKey D x.val.right = yName D i) :
    Nat.card (Neigh p x) = Fintype.card K ^ Nat.card (yName D i).2 := by
  rw [← subMass _ Fintype.card_pos]
  have z := countFibres (fun y : Axis (Kernel D K ⋊[φ] Normal q) p => mask y)
    _ (xSize cop) (fun y => Commute x.val y.val) (fun s => s ⊆ (yName D i).2)
  simp only [mul_ite,mul_one,mul_zero] at z
  apply z
  intro y
  rw [← h]
  have t : Commute y.val x.val ↔ mask y ⊆ (yKey D x.val.right).2 := by
    rw [pureX cop y,adjacent,supported faith a]; rfl
  exact (Iff.intro Commute.symm Commute.symm).trans t
end MarkerColumns
