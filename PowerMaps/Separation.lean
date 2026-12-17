import PowerMaps.Containment
namespace TreeTests
open Test
open scoped Classical
variable {A G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

def Stable (c : G → Set A) := ∀ s : Set A, ∃ H : Subgroup G, ∀ x, s ⊆ c x ↔ x ∈ H

theorem mass {p : ℕ} [Fact p.Prime] (P : IsPGroup p G) (c : G → Set A)
    (stab : Stable c) (n : ℕ) (t : Test (Set A)) :
    ∃ (H : Subgroup G) (k : ℕ), ∀ x, contains n c x t = if x ∈ H then (p : ℤ)^k else 0 := by
  classical
  induction t with
  | unit => exact ⟨⊤,0,fun x => by simp [contains]⟩
  | mark s =>
    obtain ⟨H,h⟩ := stab s
    exact ⟨H,0,fun x => by simp [contains,h]⟩
  | join a b ia ib =>
    obtain ⟨U,i,hu⟩ := ia
    obtain ⟨V,j,hv⟩ := ib
    refine ⟨U ⊓ V,i+j,fun x => ?_⟩
    by_cases h : x ∈ U <;> by_cases k : x ∈ V <;> simp [contains,hu,hv,h,k,pow_add]
  | branch a ih =>
    obtain ⟨U,i,hu⟩ := ih
    let f : G →* G := powMonoidHom n
    let L := U ⊓ f.ker
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (P.to_subgroup L)
    refine ⟨U.map f,k+i,fun x => ?_⟩
    let F := Finset.univ.filter fun y : G => y^n = x ∧ y ∈ U
    have e : contains n c x (branch a) = F.card * (p : ℤ)^i := by
      rw [contains]
      calc
        _ = ∑ y ∈ F, (p : ℤ)^i := by
          unfold F
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro y _
          by_cases k : y^n = x <;> simp [hu,k]
        _ = _ := by simp
    rw [e]
    split
    · rename_i h
      obtain ⟨y,hy,hf⟩ := Subgroup.mem_map.mp h
      change y^n = x at hf
      let e : ↥F ≃ L := {
        toFun := fun z => ⟨z.val/y, by
          obtain ⟨hz,hm⟩ := (Finset.mem_filter.mp z.property).2
          refine ⟨U.div_mem hm hy,?_⟩
          change (z.val/y)^n = 1
          rw [div_pow,hz,hf,div_eq_one]⟩
        invFun := fun z => ⟨z.val*y,by
          have eq : z.val^n = 1 := z.property.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [mul_pow,eq,one_mul,hf],
            U.mul_mem z.property.1 hy⟩⟩
        left_inv := fun _ => Subtype.ext (div_mul_cancel _ _)
        right_inv := fun _ => Subtype.ext (mul_div_cancel_right _ _) }
      have card : F.card = p^k := by simpa [Nat.card_eq_fintype_card] using (Nat.card_congr e).trans hk
      rw [card,Nat.cast_pow,pow_add]
    · rename_i h
      have no : F = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨he,hm⟩ := (Finset.mem_filter.mp hz).2
        exact h (Subgroup.mem_map.mpr ⟨z,hm,he⟩)
      simp [no]

variable {I : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i, CommGroup (B i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

def combined (c : ∀ i, B i → Set A) (x : ∀ i, B i) : Set A := {a | ∀ i, a ∈ c i (x i)}

private theorem factor (c : ∀ i, B i → Set A) (n : ℕ) (t : Test (Set A)) (x : ∀ i, B i) :
    contains n (combined c) x t = ∏ i, contains n (c i) (x i) t := by
  induction t generalizing x with
  | unit => simp [contains]
  | mark s =>
    have eq : s ⊆ combined c x ↔ ∀ i, s ⊆ c i (x i) :=
      ⟨fun h i a ha => h ha i, fun h a ha i => h i ha⟩
    simp only [contains,Fintype.prod_ite_zero,eq,Finset.prod_const_one]
  | join a b ia ib => simp only [contains,ia,ib,Finset.prod_mul_distrib]
  | branch a ih =>
    simp only [contains]
    rw [Fintype.prod_sum (fun i (y : B i) => if y^n = x i then contains n (c i) y a else 0)]
    apply Finset.sum_congr rfl
    intro y _
    have eq : y^n = x ↔ ∀ i, y i ^ n = x i := funext_iff
    simp only [Fintype.prod_ite_zero,eq,ih]

theorem extract (p : I → ℕ) (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (P : ∀ i, IsPGroup (p i) (B i)) (c : ∀ i, B i → Set A) (stab : ∀ i, Stable (c i))
    (n : ℕ) (t : Test (Set A)) (i : I) :
    contains n (c i) 1 t =
      (p i : ℤ) ^ ((contains n (combined c) 1 t).toNat.factorization (p i)) := by
  have h (j : I) : ∃ k : ℕ, contains n (c j) 1 t = (p j : ℤ)^k := by
    have : Fact (p j).Prime := ⟨prime j⟩
    obtain ⟨H,k,e⟩ := mass (P j) (c j) (stab j) n t
    exact ⟨k,by simpa using e 1⟩
  choose k hk using h
  have val : contains n (combined c) 1 t = ((∏ j, p j ^ k j : ℕ) : ℤ) := by
    rw [factor,Finset.prod_natCast]
    exact Finset.prod_congr rfl fun j _ => by rw [Pi.one_apply,hk,Nat.cast_pow]
  rw [hk,val,Int.toNat_natCast,Nat.factorization_prod_apply
    (fun j _ => pow_ne_zero _ (prime j).ne_zero)]
  rw [Finset.sum_eq_single i]
  · rw [(prime i).factorization_pow,Finsupp.single_eq_same]
  · intro j _ hj
    rw [(prime j).factorization_pow,Finsupp.single_eq_of_ne (inj.ne hj.symm)]
  · simp
end TreeTests
#print axioms TreeTests.extract
