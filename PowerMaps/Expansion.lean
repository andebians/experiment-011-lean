import PowerMaps.LogXY
import Mathlib.Analysis.Asymptotics.Defs
namespace MarkerColumns
open Real OrbitCounts Filter Asymptotics

theorem scalePow {Q d : ℕ} (n : ℕ) (hd : 0 < d) (h : 2 ≤ Q) :
    scale (d*Q^n) ≤ (2*scale d+n)*log Q := by
  have e := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_one] at e
  have u : log 2 ≤ log (Q:ℝ) := log_le_log (by norm_num) (by exact_mod_cast h)
  have p := scale_pos d
  unfold scale at *
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  nlinarith

theorem expansion {q m i j k l : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    (fun Q : ℕ => log (XY q m Q i j:ℝ)-log (XY q m Q k l:ℝ) -
      ((1/(i:ℝ)-1/k)*entropy (↑(Q^dimM q m:ℕ))+
       (1/(j:ℝ)-1/l)*entropy (↑(coeff q*Q^dimM q m:ℕ)))) =O[atTop]
       (fun Q : ℕ => (Q:ℝ)^(dimM q m-2)*log Q) := by
  let d := q+coeff q+1
  refine isBigO_iff.mpr ⟨2*(budget q m:ℝ)*q*(2*scale d+dimM q m),?_⟩
  filter_upwards [eventually_ge_atTop 2] with Q h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (pow_nonneg (Nat.cast_nonneg Q) (dimM q m-2)) (log_natCast_nonneg Q))]
  have a := logXY hq hm lt h hi hj
  have b := logXY hq hm lt h hk hl
  have c := (abs_sub _ _).trans (add_le_add a b)
  refine le_trans ?_ (c.trans ?_)
  · apply le_of_eq
    unfold lead
    congr 1
    ring
  rw [← two_mul,Nat.cast_mul,Nat.cast_pow]
  have g := scalePow (dimM q m) (show 0 < d by unfold d; omega) h
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left g (by positivity)) (by positivity)) (by positivity)) ?_
  apply le_of_eq; ring
end MarkerColumns
