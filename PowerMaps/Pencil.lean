import PowerMaps.AxisMass
namespace MarkerColumns
open GraphCount Single Col Line
open scoped Classical
variable {q : ℕ} [Fact q.Prime] (D : Set (ZMod q)) [Fintype D] [Fintype (Col D)]

def pencil (q m : ℕ) (f : ℕ → ℕ) (marker : Bool) :=
  if marker then f m + q*f 3 else f q + (m*f 3 + (q-m)*f 2)
def isZ : Col D → Bool
  | Z _ => true
  | _ => false

theorem penSum (c : Col D) (f : ℕ → ℕ) :
    (∑ l, if c ∈ onLine D l then f (len D l) else 0) =
      pencil q (Fintype.card D) f (isZ D c) := by
  let g (l : Line q) := if c ∈ onLine D l then f (sizes D l) else 0
  have eq : (∑ l, g l) = ∑ a, g ((lineEquiv q).symm a) :=
    (Fintype.sum_equiv (lineEquiv q).symm _ _ (fun _ => rfl)).symm
  have shift : (∑ z : ZMod q × ZMod q, g (cross z.1 z.2)) =
      ∑ d : ZMod q, ∑ i : ZMod q, g (cross i (d+i)) := by
    let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
      ⟨fun z => (z.2-z.1,z.1),fun z => (z.2,z.1+z.2),by intro z; simp,by intro z; simp⟩
    rw [← Fintype.sum_prod_type' ]
    apply Fintype.sum_equiv e
    intro z
    simp [e]
  let h (d : ZMod q) := if d ∈ D then f 3 else f 2
  have tot : (∑ d, h d) = Fintype.card D*f 3 + (q-Fintype.card D)*f 2 := by
    unfold h
    rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
    have a : (Finset.univ.filter (fun d => d ∈ D)).card = Fintype.card D := by
      rw [← Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α := ↥D)]
      exact (Fintype.card_subtype _).symm
    have b := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun d => d ∈ D)
    rw [Finset.card_univ,ZMod.card,a] at b
    rw [a,show (Finset.univ.filter (fun d => d ∉ D)).card = q-Fintype.card D by omega]
  have inn (d : ZMod q) : (∑ i : ZMod q, g (cross i (d+i))) =
      match c with
      | X _ | Y _ => h d
      | Z t => if t.val = d then q*f 3 else 0 := by
    cases c with
    | X x => simp [g,onLine,sizes,h,apply_ite f]
    | Y y =>
      have e (i : ZMod q) : y = d+i ↔ y-d = i := by constructor <;> intro hh <;> linear_combination hh
      simp [g,onLine,sizes,h,e,apply_ite f]
    | Z t =>
      by_cases e : t.val = d
      · subst d; simp [g,onLine,sizes,t.property,ZMod.card]
      · simp [g,onLine,e]
  simp_rw [sizeLine D]
  change (∑ l, g l) = _
  rw [eq,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change _ + (_ + (_ + ∑ z : ZMod q × ZMod q, g (cross z.1 z.2))) = _
  rw [shift]
  simp_rw [inn]
  cases c <;> simp [lineEquiv,g,onLine,sizes,tot,pencil,isZ]

end MarkerColumns
