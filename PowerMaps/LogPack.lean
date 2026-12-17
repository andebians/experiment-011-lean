import PowerMaps.LogJ
namespace MarkerColumns
open Real OrbitCounts

def terms (q m : ℕ) := 2+1+q*m+q*(q-m)

theorem total_le {q m B : ℕ} {f : ℕ → ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (h : ∀ s, 2 ≤ s → s ≤ q → f s ≤ B) : total q m f ≤ terms q m*B := by
  unfold total terms
  simp only [add_mul,one_mul]
  gcongr <;> apply h <;> omega

theorem pack_pos {f : ℕ → ℕ} (q m : ℕ) (h : ∀ s, 0 < f s) : 0 < pack q m f := by
  unfold pack
  exact mul_pos (mul_pos (mul_pos (pow_pos (h _) _) (h _)) (pow_pos (h _) _)) (pow_pos (h _) _)

theorem logTimes {x y : ℕ} (a : 0 < x) (b : 0 < y) :
    log (↑(x*y) : ℝ) = log x+log y := by rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]

theorem logPack {q m B d : ℕ} (f : ℕ → ℕ) (hd : 0 < d)
    (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q) (h : ∀ s, 2 ≤ s → s ≤ q → f s ≤ B) :
    |log (pack q m (fun s => J d (f s)) : ℝ)| ≤ (terms q m:ℝ)*(B*scale B) := by
  have a (s) := jpos hd (f s)
  have b (s) (u : 2 ≤ s) (v : s ≤ q) := logJsmall hd (h s u v)
  rw [abs_of_nonneg (log_natCast_nonneg _)]
  unfold pack terms
  rw [logTimes (mul_pos (mul_pos (pow_pos (a _) _) (a _)) (pow_pos (a _) _)) (pow_pos (a _) _),
    logTimes (mul_pos (pow_pos (a _) _) (a _)) (pow_pos (a _) _),
    logTimes (pow_pos (a _) _) (a _)]
  simp only [Nat.cast_pow,log_pow,Nat.cast_add,add_mul,Nat.cast_one,one_mul]
  have z (s) (u : 2 ≤ s) (v : s ≤ q) := (le_abs_self _).trans (b s u v)
  gcongr <;> apply z <;> omega

theorem absFive {a b c d e A B C D E : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E) :
    |a+(b+c)+(d+e)| ≤ A+(B+C)+(D+E) := by
  have z {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :=
    (abs_add_le x y).trans (add_le_add hx hy)
  exact z (z ha (z hb hc)) (z hd he)
end MarkerColumns
