import PowerMaps.ClosedCount
import PowerMaps.OnePower
namespace MarkerColumns
open scoped Classical
open GraphCount Single
variable {X I T G : Type} [Fintype X] [Fintype I] [Group G] [Finite G] {p q : ℕ}

theorem aggregate (k : X → Prop × T) (w : X → ℕ) (m : I → Prop × T)
    (inj : Function.Injective m) (cover : ∀ x, ∃ i, m i = k x) (f : X → ℕ) (a : I → ℕ)
    (h : ∀ i x, k x = m i → f x = a i) :
    ∑ x, w x * f x = ∑ i, massOf k w (m i) * a i := by
  rw [← totalMass k (fun x => w x * f x) m inj cover]
  apply Finset.sum_congr rfl
  intro i _
  unfold massOf
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split
  · next e => exact congrArg (w x * ·) (h i x e)
  · simp

theorem countFibres {Y : Type} [Finite Y] (g : Y → X) (w : X → ℕ)
    (fib : ∀ x, Nat.card {y // g y = x} = w x) (r : Y → Prop) (s : X → Prop)
    (eq : ∀ y, r y ↔ s (g y)) :
    Nat.card {y // r y} = ∑ x, w x * (if s x then 1 else 0) := by
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
      ← Fintype.sum_fiberwise g (fun y => if r y then (1:ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← fib x,Nat.card_eq_fintype_card]
  have h (y : {y // g y = x}) : r y.val ↔ s x := by rw [eq,y.property]
  simp [h]

def bin (t z : ℕ × ℕ) := if z = t then 1 else 0

theorem axisHist [hp : Fact p.Prime] (g : Axis G p → X) (w : X → ℕ)
    (fib : ∀ x, Nat.card {y // g y = x} = w x)
    (k : X → Prop × T) (m : I → Prop × T)
    (inj : Function.Injective m) (cover : ∀ x, ∃ i, m i = k x)
    (flag : ∀ y, (k (g y)).1 = (y.val = 1))
    (a : I → ℕ) (deg : ∀ i y, k (g y) = m i → Nat.card (Neigh q y) = a i) (t : ℕ × ℕ) :
    Nat.card {x : Axis G p // profile q x = t} =
      ∑ i, massOf k w (m i) * bin t (if (m i).1 then 1 else p,a i) := by
  let := Fintype.ofFinite (Axis G p)
  let key (x : Axis G p) := k (g x)
  have card (i) : Nat.card {x // key x = m i} = massOf k w (m i) := by
    rw [countFibres g w fib _ (fun z => k z = m i) (fun _ => Iff.rfl)]
    simp [massOf,mul_ite]
  have z (i) : massOf key (fun _ => 1) (m i) = massOf k w (m i) := by
    rw [← card,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]; rfl
  simp_rw [← z]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  have h := aggregate key (fun _ => 1) m inj (fun x => cover (g x))
    (fun x => bin t (profile q x)) (fun i => bin t (if (m i).1 then 1 else p,a i))
  simp only [one_mul] at h
  apply h
  intro i x hx
  apply congrArg (bin t)
  apply Prod.ext _ (deg i x hx)
  change orderOf x.val = if (m i).1 then 1 else p
  change k (g x) = _ at hx
  rw [← hx]
  by_cases e : x.val = 1
  · simp [flag,e]
  · simpa [flag,e] using orderOf_eq_prime x.property e

end MarkerColumns
