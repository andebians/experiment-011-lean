import PowerMaps.IntersectionCounts

namespace IntersectionCounts
variable {ι : Type}
-- A factor of order p^a is recorded by (a, support).
abbrev Factors (ι : Type) := List (Nat × (ι → Bool))

def layer (A : Factors ι) (h : Nat) : Rows ι :=
  (A.filter fun t => h < t.1).map Prod.snd

def weight (A : Factors ι) (h : Nat) (s : List ι) : Nat :=
  (A.map fun t => if s.all t.2 then min h t.1 else 0).sum

theorem difference (A : Factors ι) (h : Nat) (s : List ι) :
    weight A (h+1) s = weight A h s + hits (layer A h) s := by
  induction A with
  | nil => simp [weight, hits, layer]
  | cons t A ih =>
    by_cases ha : h < t.1 <;> cases hs : s.all t.2 <;>
      simp [weight, hits, layer, ha, hs, -List.all_eq_true] at ih ⊢ <;> omega

theorem boundedWeights {A B : Factors ι} {k e : Nat}
    (small : A.length < 2^k)
    (tests : ∀ h, h ≤ e → ∀ s, List.length s ≤ k → weight A h s = weight B h s)
    (h : Nat) (he : h ≤ e) (s : List ι) : weight A h s = weight B h s := by
  induction h with
  | zero =>
    have z (C : Factors ι) : weight C 0 s = 0 := by
      induction C with
      | nil => rfl
      | cons t C ih => simp [weight] at ih ⊢; exact ih
    rw [z,z]
  | succ h ih =>
    have agree : Agree (layer A h) (layer B h) k := by
      intro t ht
      have a := tests (h+1) he t ht
      rw [difference, difference, tests h (by omega) t ht] at a
      exact Nat.add_left_cancel a
    have size : (layer A h).length < 2^k := by
      unfold layer
      rw [List.length_map]
      exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) small
    rw [difference, difference, ih (by omega), allCounts agree size s]
end IntersectionCounts
#print axioms IntersectionCounts.boundedWeights
