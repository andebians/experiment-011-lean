import Mathlib

namespace TreeTests
variable {I J T C X Y : Type}

-- Finite interpolation. Products of tests are represented by gluing roots.
theorem matchRows [Fintype I] [Fintype J] (f : I → T → ℤ) (g : J → T → ℤ)
    (unit : T) (join : T → T → T)
    (fu : ∀ i, f i unit = 1) (gu : ∀ j, g j unit = 1)
    (fm : ∀ i a b, f i (join a b) = f i a * f i b)
    (gm : ∀ j a b, g j (join a b) = g j a * g j b)
    (tot : ∀ a, ∑ i, f i a = ∑ j, g j a) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  classical
  have card (p : T → ℤ) : Fintype.card {i // f i = p} = Fintype.card {j // g j = p} := by
    let S := ((Finset.univ.image f) ∪ (Finset.univ.image g)).erase p
    have sep (u : T → ℤ) (hu : u ∈ S) : ∃ t, p t ≠ u t := by
      by_contra! h
      exact (Finset.mem_erase.mp hu).1 (funext h).symm
    have : Nonempty T := ⟨unit⟩
    choose! t ht using sep
    let P (s : Finset (T → ℤ)) (v : T → ℤ) := ∏ u ∈ s, (v (t u) - u (t u))
    have eq (s : Finset (T → ℤ)) (a : T) :
        ∑ i, f i a * P s (f i) = ∑ j, g j a * P s (g j) := by
      induction s using Finset.induction_on generalizing a with
      | empty => simpa [P] using tot a
      | @insert u s hu ih =>
        have step (v : T → ℤ) (w : ℤ) :
            w * P (insert u s) v = w * v (t u) * P s v - w * P s v * u (t u) := by
          unfold P
          rw [Finset.prod_insert hu]
          ring
        simp only [step, Finset.sum_sub_distrib, ← Finset.sum_mul, ← fm, ← gm, ih]
    have pos : P S p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u h => sub_ne_zero.mpr (ht u h)
    have val (v : T → ℤ) (hv : v ∈ Finset.univ.image f ∪ Finset.univ.image g) :
        P S v = (if v = p then (1 : ℤ) else 0) * P S p := by
      by_cases h : v = p
      · simp [h]
      · simp only [h, ↓reduceIte, zero_mul]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,hv⟩) (sub_self _)
    have left (i : I) := val (f i) (by simp)
    have right (j : J) := val (g j) (by simp)
    have e := eq S unit
    simp only [fu,gu,one_mul,left,right,← Finset.sum_mul,Finset.sum_boole] at e
    have ce := mul_right_cancel₀ pos e
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact_mod_cast ce
  let r := fun p => Fintype.equivOfCardEq (card p)
  refine ⟨Equiv.ofFiberEquiv r, ?_⟩
  intro i
  rw [Equiv.ofFiberEquiv_apply]
  exact (r (f i) ⟨i,rfl⟩).property.symm

inductive Test (C : Type) where
  | unit
  | mark (c : C)
  | join (a b : Test C)
  | branch (a : Test C)

structure System (X C : Type) where
  color : X → C
  child : X → Finset X

open Test
variable [DecidableEq C]

def count (S : System X C) (x : X) : Test C → ℤ
  | unit => 1
  | mark c => if S.color x = c then 1 else 0
  | join a b => count S x a * count S x b
  | branch a => ∑ i : ↥(S.child x), count S i.val a

theorem children (S : System X C) (T : System Y C) (x : X) (y : Y)
    (eq : count S x = count T y) :
    S.color x = T.color y ∧
    ∃ e : ↥(S.child x) ≃ ↥(T.child y), ∀ i, count S i.val = count T (e i).val := by
  constructor
  · have h := congrFun eq (mark (T.color y))
    simpa [count] using h
  · exact matchRows (fun i : ↥(S.child x) => count S i.val)
      (fun j : ↥(T.child y) => count T j.val) unit join
      (fun _ => by rw [count]) (fun _ => by rw [count])
      (fun _ _ _ => by rw [count]) (fun _ _ _ => by rw [count])
      (fun a => by simpa only [count] using congrFun eq (branch a))
end TreeTests
#print axioms TreeTests.children
