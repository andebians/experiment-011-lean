import PowerMaps.LogFactorial
namespace MarkerColumns
open Real OrbitCounts

theorem jpos {d : ℕ} (hd : 0 < d) (N : ℕ) : 0 < J d N :=
  Nat.mul_pos (pow_pos hd _) (Nat.factorial_pos _)

theorem logJsmall {d N B : ℕ} (hd : 0 < d) (h : N ≤ B) :
    |log (J d N : ℝ)| ≤ (B:ℝ)*scale B := by
  have k := Nat.div_le_self N d
  have e : J d N ≤ B^B := by
    by_cases z : B = 0
    · subst B; have : N = 0 := by omega
      simp [this,J]
    unfold J
    refine (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)).trans ?_
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left ((Nat.mul_div_le N d).trans h) _).trans
      (Nat.pow_le_pow_right (by omega) (k.trans h))
  rw [abs_of_nonneg (log_natCast_nonneg _)]
  have g := log_le_log (Nat.cast_pos.mpr (jpos hd N) : (0:ℝ) < _) (Nat.cast_le.mpr e)
  rw [Nat.cast_pow,log_pow] at g
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) B]

theorem logJmain {d M N : ℕ} (hd : 0 < d) (h : M ≤ N) :
    |log (J d M : ℝ)-entropy N/d| ≤ (2+((N:ℝ)-M))*scale N := by
  let k := M/d
  have hm : d*k ≤ M := Nat.mul_div_le M d
  have hk : k ≤ N := (Nat.div_le_self M d).trans h
  have t : 0 < (d:ℝ) := by positivity
  have eq : log (J d M : ℝ)-entropy (↑(d*k))/d =
      log (k.factorial : ℝ)-entropy k := by
    change log (↑(d^k * k.factorial) : ℝ) - _ = _
    by_cases z : k = 0
    · simp [z,entropy]
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,
      Nat.cast_mul,entropy,log_mul t.ne' (by positivity),entropy]
    field_simp
    ring
  have a : |log (k.factorial : ℝ)-entropy k| ≤ scale N := by
    refine le_trans ?_ (scale_mono hk)
    by_cases z : k = 0
    · simp [z,entropy,scale]
    have g := factorialLog k (Nat.pos_of_ne_zero z)
    rw [abs_of_nonneg (by linarith [g.1])]
    exact g.2
  have b : |entropy N/d-entropy (↑(d*k))/d| ≤ (1+((N:ℝ)-M))*scale N := by
    rw [← sub_div,abs_div,abs_of_pos t,div_le_iff₀ t,mul_right_comm]
    refine (variation (hm.trans h)).trans (mul_le_mul_of_nonneg_right ?_ (scale_pos N).le)
    have e : M ≤ d*k+d := by
      have := Nat.mod_add_div M d
      have := Nat.mod_lt M hd
      unfold k; omega
    have f : (M:ℝ) ≤ ↑(d*k)+d := by exact_mod_cast e
    have g : (M:ℝ) ≤ N := by exact_mod_cast h
    have u : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  rw [← eq] at a
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans (by apply le_of_eq; ring))
end MarkerColumns
