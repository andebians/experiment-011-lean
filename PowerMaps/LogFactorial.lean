import PowerMaps.ClosedCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace MarkerColumns
open Real OrbitCounts

noncomputable def entropy (x : ℝ) := x*(log x-1)

theorem slopes {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ entropy y-entropy x ∧ entropy y-entropy x ≤ (y-x)*log y := by
  have z {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b*(log a-log b) ≤ a-b := by
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have g := mul_le_mul_of_nonneg_left h hb.le
    rwa [mul_sub b (a / b),mul_div_cancel₀ _ hb.ne',mul_one] at g
  unfold entropy
  constructor <;> nlinarith only [z hx hy,z hy hx]

theorem factorialLog (n : ℕ) (hn : 0 < n) :
    1 ≤ log (n.factorial : ℝ) - entropy n ∧
    log (n.factorial : ℝ) - entropy n ≤ 1+log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [entropy]
  | succ n h ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_add_one]
    have s := slopes (x := (n : ℝ)) (y := n+1) (by positivity) (by positivity)
    constructor <;> linarith

noncomputable def scale (N : ℕ) := 1+log (N : ℝ)
theorem scale_pos (N : ℕ) : 0 < scale N := by
  unfold scale; linarith [log_natCast_nonneg N]
theorem scale_mono {M N : ℕ} (h : M ≤ N) : scale M ≤ scale N := by
  unfold scale
  by_cases z : M = 0
  · simp [z,log_natCast_nonneg]
  gcongr

theorem variation {M N : ℕ} (h : M ≤ N) :
    |entropy N-entropy M| ≤ ((N:ℝ)-M)*scale N := by
  unfold scale
  by_cases z : M = 0
  · subst M
    simp only [entropy,Nat.cast_zero,zero_mul,sub_zero]
    apply abs_le.mpr
    constructor <;> nlinarith [log_natCast_nonneg N]
  have hm : 0 < M := Nat.pos_of_ne_zero z
  have hn := hm.trans_le h
  have s := slopes (x := M) (y := N) (by positivity) (by positivity)
  have p : 0 ≤ (N : ℝ)-M := sub_nonneg.mpr (by exact_mod_cast h)
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg p (log_natCast_nonneg M),mul_nonneg p (log_natCast_nonneg N)]
end MarkerColumns
