import PowerMaps.Expansion
import Mathlib.Analysis.Asymptotics.Theta
namespace MarkerColumns
open Real Filter Asymptotics
open scoped Topology

noncomputable def normalizer (n Q : ℕ) := (Q:ℝ)^n*log Q

theorem normLimit (n c : ℕ) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun Q : ℕ => (↑(c*Q^n:ℕ):ℝ)*(log (↑(c*Q^n:ℕ):ℝ)-d)/normalizer n Q)
      atTop (𝓝 ((c:ℝ)*n)) := by
  have z := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop
    (log (c:ℝ)-d)
  have h := (z.add_const (n:ℝ)).const_mul (c:ℝ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with Q hQ
  have l := log_pos (show (1:ℝ) < Q by exact_mod_cast hQ)
  simp only [Function.comp_apply,normalizer,Nat.cast_mul,Nat.cast_pow]
  rw [log_mul (by positivity) (by positivity),log_pow]
  field_simp
  ring

theorem lowerOrder {n : ℕ} (hn : 2 < n) :
    (fun Q : ℕ => normalizer (n-2) Q) =o[atTop] normalizer n := by
  have z : (fun Q : ℕ => (Q:ℝ)^(n-2)) =o[atTop] (fun Q => (Q:ℝ)^n) := by
    apply (isLittleO_iff_tendsto ?_).mpr
    · have g := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at g
      apply g.congr'
      filter_upwards [eventually_ge_atTop 1] with Q hQ
      change (Q:ℝ)⁻¹^2 = _ / _
      conv_rhs => rhs; rw [← Nat.sub_add_cancel (by omega : 2 ≤ n),pow_add]
      field_simp
    · intro x h
      have : (x:ℝ) = 0 := by by_contra ne; exact (pow_ne_zero n ne) h
      rw [this,zero_pow (by omega : n-2 ≠ 0)]
  exact z.mul_isBigO (isBigO_refl (fun Q : ℕ => log Q) atTop)

theorem growth {q m i j k l : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (positive : 0 < (1/(i:ℝ)-1/k)+(1/(j:ℝ)-1/l)*coeff q) :
    (fun Q : ℕ => log (XY q m Q i j:ℝ)-log (XY q m Q k l:ℝ)) =Θ[atTop]
      (fun Q : ℕ => (↑(q^3*Q^dimM q m:ℕ):ℝ)*log (↑(q^3*Q^dimM q m:ℕ):ℝ)) := by
  let n := dimM q m
  have hn : 2 < n := by unfold n dimM; omega
  have nc : 0 < coeff q := Nat.mul_pos (by omega) (by omega)
  have e := ((expansion hq hm lt hi hj hk hl).trans_isLittleO
    (lowerOrder hn)).tendsto_div_nhds_zero
  have a := (normLimit n 1 (by decide) 1).const_mul (1/(i:ℝ)-1/k)
  have b := (normLimit n (coeff q) nc 1).const_mul (1/(j:ℝ)-1/l)
  have u := e.add (a.add b)
  simp only [one_mul,Nat.cast_one,zero_add] at u
  have v := normLimit n (q^3) (by positivity) 0
  simp only [sub_zero] at v
  refine IsTheta.trans (g := normalizer n) ?_ (isTheta_of_div_tendsto_nhds_ne_zero v (by positivity))
  apply IsTheta.symm
  refine isTheta_of_div_tendsto_nhds_ne_zero ?_
    (show (1/(i:ℝ)-1/k)*n+(1/(j:ℝ)-1/l)*(coeff q*(n:ℝ)) ≠ 0 from ?_)
  · apply u.congr'
    filter_upwards with Q
    unfold entropy
    dsimp [n]
    ring
  · rw [← mul_assoc,← add_mul]
    exact (mul_pos positive (by positivity)).ne'

theorem equalProducts {i j k l : ℕ} (a : 1/(i:ℝ)-1/k = 0)
    (b : 1/(j:ℝ)-1/l = 0) (q m Q : ℕ) : XY q m Q i j = XY q m Q k l := by
  simp only [one_div,sub_eq_zero,inv_inj,Nat.cast_inj] at a b
  rw [a,b]
end MarkerColumns
