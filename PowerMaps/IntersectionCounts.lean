import Std

namespace IntersectionCounts
variable {ι : Type}

abbrev Rows (ι : Type) := List (ι → Bool)

def hits (A : Rows ι) (s : List ι) : Nat :=
  (A.filter fun f => s.all f).length

def side (A : Rows ι) (i : ι) (v : Bool) : Rows ι :=
  A.filter fun f => f i == v

@[simp] theorem empty (A : Rows ι) : hits A [] = A.length := by
  simp [hits]

theorem yes (A : Rows ι) (i : ι) (s : List ι) :
    hits (side A i true) s = hits A (i :: s) := by
  induction A with
  | nil => rfl
  | cons f A ih =>
    cases h : f i <;> cases k : s.all f <;>
      simp [hits, side, h, k] at ih ⊢ <;> omega

theorem splitHits (A : Rows ι) (i : ι) (s : List ι) :
    hits (side A i true) s + hits (side A i false) s = hits A s := by
  induction A with
  | nil => rfl
  | cons f A ih =>
    cases h : f i <;> cases k : s.all f <;>
      simp [hits, side, h, k] at ih ⊢ <;> omega

def Agree (A B : Rows ι) (k : Nat) : Prop :=
  ∀ s : List ι, s.length ≤ k → hits A s = hits B s

theorem restrict {A B : Rows ι} {k : Nat} (h : Agree A B (k+1))
    (i : ι) (v : Bool) : Agree (side A i v) (side B i v) k := by
  intro s hs
  have hp : hits (side A i true) s = hits (side B i true) s := by
    rw [yes, yes]
    exact h _ (by simp [hs])
  cases v
  · have := h s (by omega)
    have ha := splitHits A i s
    have hb := splitHits B i s
    omega
  · exact hp

-- Descend to a first discrepancy whose tail still agrees.
theorem fork {A B : Rows ι} (he : A.length = B.length)
    (s : List ι) (bad : hits A s ≠ hits B s) :
    ∃ i t, ∀ v, hits (side A i v) t ≠ hits (side B i v) t := by
  induction s with
  | nil => simp [he] at bad
  | cons i t ih =>
    by_cases h : hits A t = hits B t
    · refine ⟨i, t, ?_⟩
      have ha := splitHits A i t
      have hb := splitHits B i t
      rw [yes] at ha hb
      intro v
      cases v
      · omega
      · simpa only [yes] using bad
    · exact ih h

theorem lower {A B : Rows ι} {k : Nat} (h : Agree A B k)
    (s : List ι) (bad : hits A s ≠ hits B s) : 2^k ≤ A.length := by
  have he : A.length = B.length := by simpa using h [] (by simp)
  induction k generalizing A B s with
  | zero =>
    cases A with
    | nil =>
      cases B with
      | nil => exact False.elim (bad rfl)
      | cons => simp at he
    | cons => simp
  | succ k ih =>
    obtain ⟨i,t,ht⟩ := fork he s bad
    have step (v : Bool) : 2^k ≤ (side A i v).length := by
      apply ih (restrict h i v) t (ht v)
      simpa using restrict h i v [] (by simp)
    have ha := splitHits A i []
    simp only [empty] at ha
    rw [Nat.pow_succ]
    have := step true
    have := step false
    omega

theorem allCounts {A B : Rows ι} {k : Nat} (h : Agree A B k)
    (small : A.length < 2^k) (s : List ι) : hits A s = hits B s := by
  apply Classical.byContradiction
  intro bad
  exact Nat.not_le.mpr small (lower h s bad)

end IntersectionCounts
