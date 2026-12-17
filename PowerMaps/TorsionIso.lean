import PowerMaps.Primary
namespace KernelIso
open scoped Classical
abbrev Cyc (p a : ℕ) := Multiplicative (ZMod (p^a))
abbrev Parts {I : Type} (p a : I → ℕ) := ∀ i, Cyc (p i) (a i)

noncomputable def mass (G : Type) [CommGroup G] (n : ℕ) := Nat.card {x : G // x^n = 1}

theorem transport {G H : Type} [CommGroup G] [CommGroup H] (e : G ≃* H) (n : ℕ) :
    mass G n = mass H n := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (fun x => by change x^n = 1 ↔ e x ^ n = 1; rw [← map_pow,map_eq_one_iff _ e.injective])

theorem parts (G : Type) [CommGroup G] [Finite G] :
    ∃ (I : Type) (_ : Fintype I) (p a : I → ℕ), (∀ i, (p i).Prime) ∧
      (∀ i, 0 < a i) ∧ Nonempty (G ≃* Parts p a) := by
  obtain ⟨I,fi,p,hp,a,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let f := e.trans (DirectSum.addEquivProd _)
  let g : G ≃* Parts p a :=
    { toFun := fun x i => Multiplicative.ofAdd (f (Additive.ofMul x) i)
      invFun := fun x => (f.symm (fun i => (x i).toAdd)).toMul
      left_inv := fun x => by change (f.symm (f _)).toMul = _; simp
      right_inv := fun x => by
        funext i
        change Multiplicative.ofAdd (f (f.symm (fun j => (x j).toAdd)) i) = _
        simp
      map_mul' := fun x y => by
        funext i
        change Multiplicative.ofAdd (f (Additive.ofMul x + Additive.ofMul y) i) = _
        rw [map_add]; rfl }
  let J := {i : I // 0 < a i}
  refine ⟨J,inferInstance,fun i => p i.val,fun i => a i.val,fun i => hp i.val,fun i => i.property,?_⟩
  let r : Parts p a →* Parts (fun i : J => p i.val) (fun i => a i.val) :=
    { toFun := fun x i => x i.val, map_one' := rfl, map_mul' := by intros; rfl }
  refine ⟨g.trans (MulEquiv.ofBijective r ⟨?_,?_⟩)⟩
  · intro x y h
    funext i
    by_cases hi : 0 < a i
    · exact congrFun h ⟨i,hi⟩
    · have ha := Nat.eq_zero_of_not_pos hi
      have sub : Subsingleton (Cyc (p i) (a i)) := by unfold Cyc; rw [ha,pow_zero]; infer_instance
      exact Subsingleton.elim _ _
  · intro y
    refine ⟨fun i => if h : 0 < a i then y ⟨i,h⟩ else 1,?_⟩
    funext i
    exact dite_eq_left i.property

variable {I : Type} [Fintype I] (p a : I → ℕ) (hp : ∀ i, (p i).Prime)
include hp in
theorem size (n : ℕ) : mass (Parts p a) n = ∏ i, (p i ^ a i).gcd n := by
  let E : {x : Parts p a // x^n = 1} ≃ (∀ i, ↥(powMonoidHom (α := Cyc (p i) (a i)) n).ker) :=
    { toFun := fun x i => ⟨x.val i,congrFun x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,funext fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold mass
  rw [Nat.card_congr E,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let : NeZero (p i ^ a i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  rw [IsCyclic.card_powMonoidHom_ker]
  have e : Nat.card (Cyc (p i) (a i)) = p i ^ a i := by
    rw [Nat.card_congr (Multiplicative.toAdd : Cyc (p i) (a i) ≃ ZMod (p i ^ a i)),
      Nat.card_eq_fintype_card,ZMod.card]
  rw [e]

open Primary
variable {m : ℕ}
include hp in
theorem member (hm : m ≠ 0) (ha : ∀ i, 0 < a i) (div : Nat.card (Parts p a) ∣ m)
    (i : I) : p i ∈ m.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hp i,dvd_trans ?_ div,hm⟩
  unfold Parts
  rw [Nat.card_pi]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun j => Nat.card (Cyc (p j) (a j))) (Finset.mem_univ i))
  let : NeZero (p i ^ a i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  rw [Nat.card_congr (Multiplicative.toAdd : Cyc (p i) (a i) ≃ ZMod (p i ^ a i)),
    Nat.card_eq_fintype_card,ZMod.card]
  exact dvd_pow_self _ (ha i).ne'

private theorem layer (r : ℕ) (hr : r ∈ m.primeFactors) (h : ℕ) :
    (rad m ^ h).factorization r = h := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  unfold rad
  rw [Nat.factorization_prod_apply (fun i hi => (Nat.prime_of_mem_primeFactors hi).ne_zero),
    Finset.sum_eq_single_of_mem r hr]
  · simp [(Nat.prime_of_mem_primeFactors hr).factorization]
  · intro j hj ne
    rw [(Nat.prime_of_mem_primeFactors hj).factorization,Finsupp.single_eq_of_ne ne.symm]

include hp in
theorem profile (hm : m ≠ 0) (ha : ∀ i, 0 < a i) (div : Nat.card (Parts p a) ∣ m)
    (r h : ℕ) : (mass (Parts p a) (rad m ^ h)).factorization r =
      ∑ i, if p i = r then min (a i) h else 0 := by
  have nz : rad m ≠ 0 := fun e => hm (Nat.eq_zero_of_zero_dvd (e ▸ (show rad m ∣ m from Nat.prod_primeFactors_dvd m)))
  rw [size p a hp,Nat.factorization_prod_apply (fun i _ =>
    (Nat.gcd_pos_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero nz) h)).ne')]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.factorization_gcd (pow_ne_zero _ (hp i).ne_zero) (pow_ne_zero _ nz),
    (hp i).factorization_pow,Finsupp.inf_apply]
  by_cases e : p i = r
  · subst r
    rw [layer _ (member p a hp hm ha div i),Finsupp.single_eq_same,ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne (Ne.symm e),ite_eq_right e]
    exact Nat.zero_min _

include hp in
theorem multiplicities (hm : m ≠ 0) (ha : ∀ i, 0 < a i) (div : Nat.card (Parts p a) ∣ m)
    (r h : ℕ) (hh : 0 < h) :
    let v := fun k => (mass (Parts p a) (rad m ^ k)).factorization r
    Fintype.card {i : I // (p i,a i) = (r,h)} + v (h-1) + v (h+1) = v h + v h := by
  dsimp only
  simp only [profile p a hp hm ha div,Fintype.card_subtype,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := ha i
  simp only [Prod.mk.injEq]
  by_cases e : p i = r <;> simp [e]; split_ifs <;> omega

theorem iso {G H : Type} [CommGroup G] [CommGroup H] [Finite G] [Finite H]
    (hm : m ≠ 0) (dg : Nat.card G ∣ m) (dh : Nat.card H ∣ m)
    (same : ∀ k : ℕ, mass G (rad m ^ k) = mass H (rad m ^ k)) : Nonempty (G ≃* H) := by
  obtain ⟨I,fi,p,a,hp,ha,⟨e⟩⟩ := parts G
  obtain ⟨J,fj,q,b,hq,hb,⟨f⟩⟩ := parts H
  rw [Nat.card_congr e.toEquiv] at dg
  rw [Nat.card_congr f.toEquiv] at dh
  let t (i : I) := (p i,a i)
  let u (j : J) := (q j,b j)
  have cards (x : ℕ × ℕ) : Fintype.card {i // t i = x} = Fintype.card {j // u j = x} := by
    obtain ⟨r,h⟩ := x
    by_cases hh : 0 < h
    · have v := multiplicities p a hp hm ha dg r h hh
      have z := multiplicities q b hq hm hb dh r h hh
      dsimp only at v z
      simp only [← transport e,same,transport f] at v
      exact Nat.add_right_cancel (Nat.add_right_cancel (v.trans z.symm))
    · have h0 := Nat.eq_zero_of_not_pos hh
      subst h
      simp [t,u,fun i => (ha i).ne',fun j => (hb j).ne']
  let E := Equiv.ofFiberEquiv (f := t) (g := u) (fun x => Fintype.equivOfCardEq (cards x))
  have eq (i : I) : u (E i) = t i := Equiv.ofFiberEquiv_map _ _
  let k (i : I) : Cyc (p i) (a i) ≃* Cyc (q (E i)) (b (E i)) := by
    rw [show q (E i) = p i from congrArg Prod.fst (eq i),show b (E i) = a i from congrArg Prod.snd (eq i)]
  let F : Parts p a ≃* Parts q b :=
    { toEquiv := Equiv.piCongr E (fun i => (k i).toEquiv)
      map_mul' := by
        intro x y
        funext j
        obtain ⟨i,rfl⟩ := E.surjective j
        change (Equiv.piCongr (Z := fun j => Cyc (q j) (b j)) E (fun i => (k i).toEquiv)) (x*y) (E i) = (Equiv.piCongr (Z := fun j => Cyc (q j) (b j)) E (fun i => (k i).toEquiv)) x (E i) * (Equiv.piCongr (Z := fun j => Cyc (q j) (b j)) E (fun i => (k i).toEquiv)) y (E i)
        simp only [Pi.mul_apply,Equiv.piCongr_apply_apply]
        exact map_mul (k i) _ _ }
  exact ⟨(e.trans F).trans f.symm⟩
end KernelIso
#print axioms KernelIso.iso
