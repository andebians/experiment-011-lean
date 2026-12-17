import PowerMaps.Degrees
namespace MarkerColumns
open GraphCount Single Col Line SemidirectProduct PowerIncidence
open scoped Classical

def histL (p q m Q : ℕ) (t : ℕ × ℕ) :=
  let n := 2*q+m
  let w := weightAt q Q n
  let S := fun b => (Q-1)*bin t (p,1+pencil q m w b)
  let r := Q^n-1-n*(Q-1)-total q m (many Q)
  bin t (1,1+(total q m w+isolated q Q n)) +
    ((q*S false+(q*S false+m*S true))+
    (total q m (fun s => many Q s*bin t (p,1+w s))+r*bin t (p,1)))

def histR (q m Q : ℕ) (t : ℕ × ℕ) :=
  let n := 2*q+m
  let w := weightAt q Q n
  bin t (1,Q^n)+(total q m (fun s => w s*bin t (q,Q^s))+isolated q Q n*bin t (q,1))

variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)
  [Fintype D] [Fintype (Col D)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {χ : ZMod q → K} {φ : Normal q →* MulAut (Kernel D K)}
  [Finite (Kernel D K ⋊[φ] Normal q)] (cop : p.Coprime q)
  (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ)

theorem colSum (f : Bool → ℕ) : (∑ c, f (isZ D c)) =
    q*f false+(q*f false+Fintype.card D*f true) := by
  rw [← Equiv.sum_comp (splitCol D).symm]
  simp [Fintype.sum_sum_type,splitCol,isZ,ZMod.card]

include cop faith a ne in
theorem leftHist (t : ℕ × ℕ) :
    Nat.card {x : Axis (Kernel D K ⋊[φ] Normal q) p // profile q x = t} =
      histL p q (Fintype.card D) (Fintype.card K) t := by
  have z (l : Line q) : onLine D l ≠ ∅ := by
    obtain ⟨c,_,_,h,_⟩ := two u v ne l
    exact (Set.nonempty_of_mem h).ne_empty
  rw [axisHist mask _ (xSize cop) xKey _ (xInj u v ne) (xCover u v ne)
    (xFlag cop) _ (leftDegree u v ne cop faith a),xSum u v ne _ Fintype.card_pos]
  simp only [xName,xKey,Set.singleton_ne_empty,z,↓reduceIte,xDegree,lost,nCol,
    ← sizeLine,histL]
  simp only [← sumLen (D := D)]
  rw [colSum (D := D) (fun b => (Fintype.card K-1)*bin t
    (p,1+pencil q (Fintype.card D) (weightAt q (Fintype.card K) (2*q+Fintype.card D)) b))]

include cop faith a ne in
theorem rightHist (t : ℕ × ℕ) :
    Nat.card {x : Axis (Kernel D K ⋊[φ] Normal q) q // profile p x = t} =
      histR q (Fintype.card D) (Fintype.card K) t := by
  have h : (yKey D 1).2 = Set.univ := by
    ext c; cases c <;> simp [yKey,dot]
  rw [axisHist _ _ (ySize cop faith a) (yKey D) _ (yInj u v ne) (yCover D)
    (yFlag cop) _ (rightDegree cop faith a),ySum u v ne]
  have e : (yKey D 1).1 := rfl
  have hc : Nat.card (Set.univ : Set (Col D)) = Fintype.card (Col D) := by simp
  have he : Nat.card (∅ : Set (Col D)) = 0 := by simp
  simp only [yName,e,h,↓reduceIte,hc,nCol,
    he,pow_zero,histR,← sumLen (D := D)]
  rfl
end MarkerColumns
