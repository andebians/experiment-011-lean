import PowerMaps.PowerIncidence

namespace Primary
def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p

theorem divides {m : ℕ} (hm : m ≠ 0) : m ∣ rad m ^ m := by
  unfold rad
  rw [← Finset.prod_pow]
  apply dvd_trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm))
  exact
    (show (∏ p ∈ m.primeFactors, p ^ m.factorization p) ∣ ∏ p ∈ m.primeFactors, p ^ m from
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (Nat.factorization_lt p hm).le))

variable {G H : Type} [Group G] [Group H] {m n : ℕ}

theorem iterate (f : G ≃ H) {u : ℕ} (hf : ∀ x, f (x^u) = f x ^ u) (k : ℕ) (x : G) :
    f (x^(u^k)) = f x ^ (u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, hf, ih, pow_mul]

theorem torsion (cop : m.Coprime n) (hm : m ≠ 0) (exp : ∀ x : G, x^(m*n) = 1)
    (x : G) : x^m = 1 ↔ x^(rad m ^ m) = 1 := by
  have r := (cop.of_dvd_left (show rad m ∣ m from Nat.prod_primeFactors_dvd m)).pow_left m
  constructor
  · intro h
    obtain ⟨k,hk⟩ := divides hm
    rw [hk,pow_mul,h,one_pow]
  · intro h
    have k := exp x
    rw [pow_mul] at k
    have t : (x^m)^(rad m ^ m) = 1 := by rw [← pow_mul, mul_comm, pow_mul,h,one_pow]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (r.gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one t) (orderOf_dvd_of_pow_eq_one k)))

abbrev Part (G : Type) [Group G] (m : ℕ) := {x : G // x^m = 1}

theorem recover (cop : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (exp : ∀ x : G, x^(m*n) = 1) (exp' : ∀ y : H, y^(m*n) = 1)
    (f : G ≃ H) (u : ∀ x, f (x^rad m) = f x ^ rad m)
    (v : ∀ x, f (x^rad n) = f x ^ rad n) :
    f 1 = 1 ∧ (∀ x, x^m = 1 ↔ f x ^ m = 1) ∧ (∀ y, y^n = 1 ↔ f y ^ n = 1) ∧
    ∀ x y, x^m = 1 → y^n = 1 → (Commute x y ↔ Commute (f x) (f y)) := by
  let a := rad m ^ m
  let b := rad n ^ n
  have ha : ∀ x, f (x^a) = f x ^ a := iterate f u m
  have hb : ∀ x, f (x^b) = f x ^ b := iterate f v n
  have ab : a.Coprime b :=
    ((cop.of_dvd_left (Nat.prod_primeFactors_dvd m)).of_dvd_right
      (Nat.prod_primeFactors_dvd n)).pow_left m |>.pow_right n
  have e : f 1 = 1 := by
    have z : (f 1)^(a*b) = 1 := by
      obtain ⟨k,hk⟩ := Nat.mul_dvd_mul (divides hm) (divides hn)
      change f 1 ^ (rad m ^ m * rad n ^ n) = 1
      rw [hk,pow_mul,exp',one_pow]
    rwa [pow_mul, ← ha, one_pow, ← hb, one_pow] at z
  have l (x : G) : x^m = 1 ↔ f x ^ m = 1 := by
    rw [torsion cop hm exp, torsion cop hm exp', ← iterate f u, ← e, f.injective.eq_iff]
  have r (y : G) : y^n = 1 ↔ f y ^ n = 1 := by
    rw [torsion cop.symm hn (by simpa [Nat.mul_comm] using exp : ∀ x : G, x^(n*m) = 1),
        torsion cop.symm hn (by simpa [Nat.mul_comm] using exp' : ∀ x : H, x^(n*m) = 1),
        ← iterate f v, ← e, f.injective.eq_iff]
  refine ⟨e,l,r,?_⟩
  intro x y hx hy
  have xa : x^a = 1 := (torsion cop hm exp x).mp hx
  have yb : y^b = 1 := (torsion cop.symm hn (by simpa [Nat.mul_comm] using exp) y).mp hy
  rw [PowerIncidence.joint ab xa yb, PowerIncidence.joint ab
    (show (f x)^a = 1 by rw [← ha,xa,e]) (show (f y)^b = 1 by rw [← hb,yb,e])]
  constructor
  · rintro ⟨z,h,k⟩
    exact ⟨f z,by rw [← hb,h],by rw [← ha,k]⟩
  · rintro ⟨t,h,k⟩
    obtain ⟨z,rfl⟩ := f.surjective t
    exact ⟨z,f.injective ((hb z).trans h),f.injective ((ha z).trans k)⟩
end Primary
#print axioms Primary.recover
