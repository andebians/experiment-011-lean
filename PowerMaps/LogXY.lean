import PowerMaps.LogPack
namespace MarkerColumns
open Real OrbitCounts

def coeff (q : ℕ) := (q-2)*(q-1)
def dimM (q m : ℕ) := 2*q+m
noncomputable def lead (q m Q i j : ℕ) :=
  entropy (↑(Q^dimM q m : ℕ))/i + entropy (↑(coeff q*Q^dimM q m : ℕ))/j

def budget (q m : ℕ) := dimM q m + 2*terms q m + (3+dimM q m+terms q m) + 2

theorem logXY {q m Q i j : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (hQ : 2 ≤ Q) (hi : 0 < i) (hj : 0 < j) :
    |log (XY q m Q i j : ℝ)-lead q m Q i j| ≤
    (budget q m:ℝ)*(↑(q*Q^(dimM q m-2):ℕ)*scale ((q+coeff q+1)*Q^dimM q m)) := by
  let n := dimM q m
  let H := Q^n
  let B := q*Q^(n-2)
  let L := (q+coeff q+1)*H
  let r := H-1-n*(Q-1)-total q m (many Q)
  let w := fun s : ℕ => (q-1)*Q^(n-s)
  have hn : q ≤ n-2 := by unfold n dimM; omega
  have h : 0 < Q := by omega
  have u : Q^(n-2) ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have v : Q ≤ B := (Nat.le_self_pow (by omega : n-2 ≠ 0) Q).trans u
  have x : B ≤ L := Nat.mul_le_mul (by omega : q ≤ q+coeff q+1)
    (Nat.pow_le_pow_right h (Nat.sub_le _ _))
  have y : H ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have z : coeff q*H ≤ L := Nat.mul_le_mul_right _ (by omega : coeff q ≤ q+coeff q+1)
  have sm (s : ℕ) (_ : 2 ≤ s) (b : s ≤ q) : many Q s ≤ B := by
    have g := (Nat.pow_le_pow_right h (b.trans hn)).trans u
    unfold many; omega
  have sw (s : ℕ) (a : 2 ≤ s) (_ : s ≤ q) : w s ≤ B :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right h (by omega))
  have hr : r ≤ H := by unfold r; omega
  have loss : H ≤ r + (1+n+terms q m)*B := by
    have a := Nat.mul_le_mul_left n (show Q-1 ≤ B by omega)
    have b := total_le hq hm lt sm
    simp only [add_mul,one_mul]
    unfold r; omega
  have main : 2+((H:ℝ)-r) ≤ (3+n+(terms q m:ℝ))*B := by
    have e : (H:ℝ) ≤ r+(1+(n:ℝ)+terms q m)*B := by exact_mod_cast loss
    have g : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    linarith
  have p := scale_pos H
  have t := scale_pos B
  have l := scale_pos L
  have b1 := logJsmall hi (show Q-1 ≤ B by omega)
  have b2 := logPack (many Q) hi hq hm lt sm
  have b3 := logJmain hi hr
  have b4 := logPack w hj hq hm lt sw
  have b5 := logJmain hj (le_refl (coeff q*H))
  have a1 : |(n:ℝ)*log (J i (Q-1) : ℝ)| ≤ n*(B*scale L) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
    exact b1.trans (mul_le_mul_of_nonneg_left (scale_mono x) (by positivity))
  have a3 : |log (J i r:ℝ)-entropy H/i| ≤ (3+n+(terms q m:ℝ))*(B*scale L) := by
    rw [← mul_assoc]
    exact b3.trans (mul_le_mul main (scale_mono y) p.le (by positivity))
  have a5 : |log (J j (coeff q*H):ℝ)-entropy (↑(coeff q*H))/j| ≤ 2*(B*scale L) := by
    rw [sub_self,add_zero] at b5
    apply b5.trans
    have g : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    exact mul_le_mul_of_nonneg_left ((scale_mono z).trans (le_mul_of_one_le_left l.le g)) (by norm_num)
  have e := absFive a1 b2 a3 b4 a5
  have pi := pack_pos q m (fun s => jpos hi (many Q s))
  have pj := pack_pos q m (fun s => jpos hj (w s))
  change |log (↑((J i (Q-1)^n * (_ * J i r)) * (pack q m (fun s => J j (w s)) * J j (coeff q*H))) : ℝ) -
    (entropy H/i+entropy (↑(coeff q*H))/j)| ≤ (budget q m:ℝ)*(B*scale L)
  have f := pow_pos (jpos hi (Q-1)) n
  rw [logTimes (mul_pos f (mul_pos pi (jpos hi r))) (mul_pos pj (jpos hj (coeff q*H))),
    logTimes f (mul_pos pi (jpos hi r)),logTimes pi (jpos hi r),logTimes pj (jpos hj (coeff q*H)),
    Nat.cast_pow,log_pow]
  refine le_trans ?_ (e.trans ?_)
  · apply le_of_eq; congr 1; ring
  unfold budget
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  change (n:ℝ)*_ + _ + _ ≤ (↑n+_+ (3+↑n+_)+_)*_
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scale_mono x)
    (Nat.cast_nonneg (α := ℝ) B)) (Nat.cast_nonneg (α := ℝ) (terms q m))
  linarith
end MarkerColumns
