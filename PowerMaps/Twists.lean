import Mathlib

namespace Twists
variable {G I : Type} [Group G]

abbrev Pair (G : Type) [Group G] := {f : Equiv.Perm G //
  ∀ x, f (x^2) = f x ^ 2 ∧ f (x^7) = f x ^ 7}
abbrev All (G : Type) [Group G] := {f : Equiv.Perm G // ∀ x (n : ℤ), f (x^n) = f x ^ n}

def hit (a x : G) := x^2 = a ∨ x^4 = a ∨ x^8 = a

theorem bound [Fintype G] [Fintype I] (exp : ∀ x : G, x^14 = 1)
    (r : I → G) (inj : Function.Injective r)
    (L : G → ZMod 7) (lp : ∀ x (n : ℕ), L (x^n) = n * L x)
    (one : ∀ i, L (r i) = 1) (seven : ∀ i, r i ^ 7 = 1) :
    Nat.card (All G) * 3 ^ Nat.card I ≤ Nat.card (Pair G) := by
  classical
  have cycle (x : G) : x^16 = x^2 := by rw [show 16 = 14+2 by decide,pow_add,exp,one_mul]
  have shift (x : G) (i : I) : hit (r i) (x^2) ↔ hit (r i) x := by
    unfold hit
    rw [← pow_mul,← pow_mul,← pow_mul]
    change (x^4 = _ ∨ x^8 = _ ∨ x^16 = _) ↔ _
    rw [cycle]; tauto
  have sep (i j : I) (h : hit (r j) (r i)) : i = j := by
    rcases h with e|e|e
    · have a := congrArg L e; rw [lp,one,one] at a; norm_num at a; exfalso; revert a; decide
    · have a := congrArg L e; rw [lp,one,one] at a; norm_num at a; exfalso; revert a; decide
    · rw [show 8 = 7+1 by decide,pow_add,seven,one_mul,pow_one] at e
      exact inj e
  let code (x : G) := if h : ∃ i, hit (r i) x then some h.choose else none
  have code2 (x : G) : code (x^2) = code x := by simp only [code,shift]
  have codeAt (i : I) : code (r i) = some i := by
    have h : ∃ j, hit (r j) (r i) :=
      ⟨i,Or.inr (Or.inr (by rw [show 8 = 7+1 by decide,pow_add,seven,one_mul,pow_one]))⟩
    simp only [code,h,↓reduceDIte]
    exact congrArg some (sep i _ h.choose_spec).symm
  have off (i : I) : code (r i ^ 6) = none := by
    have h : ¬ ∃ j, hit (r j) (r i ^ 6) := by
      rintro ⟨j,e|e|e⟩ <;> have a := congrArg L e <;> rw [lp,lp,one,one] at a <;> norm_num at a <;> revert a <;> decide
    simp [code,h]
  have code9 (x : G) : code (x^9) = code x := by
    rw [← code2 (x^9),← pow_mul,show 9*2 = 14+4 by decide,pow_add,exp,one_mul,
      show 4 = 2*2 by decide,pow_mul,code2,code2]
  let k (u : I → Fin 3) (x : G) := ((code x).map u).getD 0
  let T (u : I → Fin 3) (x : G) := x ^ (9 ^ (k u x).val : ℕ)
  have keep (u : I → Fin 3) (x : G) : code (T u x) = code x := by
    unfold T
    generalize (k u x).val = n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,code9,ih]
  have bij (u : I → Fin 3) : Function.Bijective (T u) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro x y h
    have eq : k u x = k u y := by unfold k; rw [← keep u x,h,keep]
    unfold T at h
    rw [eq] at h
    have recover (z : G) (i : Fin 3) : (z^(9^i.val : ℕ))^(9^(3-i.val) : ℕ) = z := by
      rw [← pow_mul,← pow_add,Nat.add_sub_of_le (by omega : i.val ≤ 3)]
      exact (pow_eq_pow_of_modEq (by decide : 9^3 ≡ 1 [MOD 14]) (exp z)).trans (pow_one z)
    exact (recover x (k u y)).symm.trans ((congrArg (fun t => t^(9^(3-(k u y).val) : ℕ)) h).trans
      (recover y (k u y)))
  have pair (u : I → Fin 3) (x : G) : T u (x^2) = T u x ^ 2 ∧ T u (x^7) = T u x ^ 7 := by
    constructor
    · unfold T k; rw [code2,← pow_mul,← pow_mul,mul_comm]
    · have aux (i : Fin 3) : (x^7)^(9^i.val : ℕ) = x^7 := by
        rw [← pow_mul]
        apply pow_eq_pow_of_modEq _ (exp x)
        fin_cases i <;> decide
      unfold T
      rw [aux,← pow_mul,mul_comm,pow_mul,aux]
  let pack (z : All G × (I → Fin 3)) : Pair G :=
    ⟨(Equiv.ofBijective (T z.2) (bij z.2)).trans z.1.val,by
      intro x
      change z.1.val (T z.2 (x^2)) = _ ∧ z.1.val (T z.2 (x^7)) = _
      rw [(pair _ _).1,(pair _ _).2]
      exact ⟨by simpa using z.1.property (T z.2 x) 2,by simpa using z.1.property (T z.2 x) 7⟩⟩
  have mono : Function.Injective pack := by
    rintro ⟨f,u⟩ ⟨g,v⟩ eq
    have e (x : G) : f.val (T u x) = g.val (T v x) :=
      congrArg (fun z : Pair G => z.val x) eq
    have uv : u = v := by
      funext i
      have a := e (r i ^ 6)
      have b := e (r i)
      simp [T,k,off] at a
      simp only [T,k,codeAt,Option.map_some,Option.getD_some] at b
      have c : f.val (r i) = g.val (r i) := by
        have t := congrArg (fun z => z^(6 : ℤ)) a
        simp only [← f.property,← g.property] at t
        have s : ((r i)^6)^(6 : ℤ) = r i := by
          rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl,zpow_natCast]
          rw [← pow_mul]
          exact (pow_eq_pow_of_modEq (by decide : 6*6 ≡ 1 [MOD 7]) (seven i)).trans (pow_one _)
        rwa [s] at t
      have same (n : ℕ) : f.val (r i ^ n) = g.val (r i ^ n) := by
        simpa using (f.property (r i) n).trans ((congrArg (fun z => z^(n : ℤ)) c).trans
          (g.property (r i) n).symm)
      rw [same] at b
      have w := congrArg L (g.val.injective b)
      rw [lp,lp,one] at w
      generalize u i = j, v i = l at *
      fin_cases j <;> fin_cases l <;> first | rfl | exfalso; exact (by decide : ¬ _) w
    subst v
    have fg : f = g := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      obtain ⟨y,rfl⟩ := (bij u).surjective x
      exact e y
    rw [fg]
  have h := Nat.card_le_card_of_injective _ mono
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin] at h
  exact h
end Twists
#print axioms Twists.bound
