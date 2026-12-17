import PowerMaps.Uniform
import PowerMaps.Primary
namespace TreeTests
open scoped Classical
open Primary
variable {G A : Type} [CommGroup G] [Fintype G] {n : ℕ}
abbrev Ix (n : ℕ) := ↥n.primeFactors
theorem isPrime (i : Ix n) : i.val.Prime := Nat.prime_of_mem_primeFactors i.property
local instance (i : Ix n) : Fact i.val.Prime := ⟨isPrime i⟩

noncomputable def Part (G : Type) [CommGroup G] (i : Ix n) : Subgroup G :=
  (Classical.choice (Sylow.nonempty (G := G) (p := i.val))).toSubgroup

omit [Fintype G] in
theorem primaryPart (i : Ix n) : IsPGroup i.val (Part G i) :=
  (Classical.choice (Sylow.nonempty (G := G) (p := i.val))).isPGroup'

theorem partSize (card : Nat.card G = n) (i : Ix n) :
    Nat.card (Part G i) = i.val ^ n.factorization i.val := by
  have h := (Classical.choice (Sylow.nonempty (G := G) (p := i.val))).card_eq_multiplicity
  rw [card] at h
  exact h

abbrev Decomp (G : Type) [CommGroup G] (n : ℕ) := ∀ i : Ix n, Part G i

def prodMap (G : Type) [CommGroup G] (n : ℕ) : Decomp G n →* G where
  toFun x := ∏ i, (x i).val
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

theorem membership (card : Nat.card G = n) (x : Decomp G n) (S : Subgroup G) :
    prodMap G n x ∈ S ↔ ∀ i, (x i).val ∈ S := by
  refine ⟨fun h i => ?_,fun h => S.prod_mem (t := Finset.univ) fun i _ => h i⟩
  let M (j : Ix n) := j.val ^ n.factorization j.val
  let N := ∏ j ∈ Finset.univ.erase i, M j
  have cop : (M i).Coprime N := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (isPrime i) (isPrime j)).mpr
      (fun e => (Finset.mem_erase.mp hj).1 (Subtype.ext e.symm)))
  have kill (j : Ix n) : (x j).val ^ M j = 1 := by
    have k : (x j) ^ Nat.card (Part G j) = 1 := pow_card_eq_one'
    rw [partSize card] at k
    exact congrArg Subtype.val k
  have e : prodMap G n x ^ N = (x i).val ^ N := by
    change (∏ j, (x j).val)^N = _
    rw [← Finset.prod_pow,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    intro j _ hj
    obtain ⟨v,hv⟩ : M j ∣ N := Finset.dvd_prod_of_mem M (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    rw [hv,pow_mul,kill,one_pow]
  obtain ⟨a,b,hab⟩ := cop.isCoprime
  have eq : ((x i).val ^ N)^b = (x i).val := by
    have z := congrArg (fun t : ℤ => (x i).val ^ t) hab
    change (x i).val ^ (a * (M i : ℤ) + b * (N : ℤ)) = (x i).val ^ (1 : ℤ) at z
    rw [zpow_add,mul_comm a,mul_comm b,zpow_mul,zpow_natCast,kill,one_zpow,one_mul,
      zpow_mul,zpow_natCast,zpow_one] at z
    exact z
  exact eq ▸ S.zpow_mem (show (x i).val ^ N ∈ S from e ▸ S.pow_mem h N) b

noncomputable def decompose (card : Nat.card G = n) : Decomp G n ≃* G := by
  apply MulEquiv.ofBijective (prodMap G n)
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have e : prodMap G n (x/y) ∈ (⊥ : Subgroup G) := by rw [map_div,h,div_self']; exact Subgroup.one_mem _
    have z := (membership card _ _).mp e
    exact div_eq_one.mp (funext fun i => Subtype.ext (z i))
  · have hn : n ≠ 0 := card ▸ Nat.card_pos.ne'
    unfold Decomp
    rw [Nat.card_pi,card]
    simp_rw [partSize card]
    exact (Finset.prod_coe_sort n.primeFactors (fun i => i ^ n.factorization i)).trans
      (Nat.prod_primeFactors_pow_factorization hn).symm
end TreeTests
#print axioms TreeTests.decompose

namespace TreeTests
open scoped Classical
open Primary
variable {G H A : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [CommGroup H] [Fintype H] [DecidableEq H] {n : ℕ}

def restrictColor (c : G → Set A) (i : Ix n) (z : Part G i) := c z.val

omit [DecidableEq G] [Fintype G] in
theorem restriction {c : G → Set A} (s : Stable c) (i : Ix n) :
    Stable (restrictColor c i) := by
  intro u
  obtain ⟨K,h⟩ := s u
  exact ⟨K.comap (Part G i).subtype,fun x => h x.val⟩

omit [DecidableEq G] in
theorem mergeColors {c : G → Set A} (s : Stable c) (card : Nat.card G = n) (x : Decomp G n) :
    c (decompose card x) = combined (restrictColor c) x := by
  ext a
  obtain ⟨K,h⟩ := s {a}
  simp only [Set.singleton_subset_iff] at h
  exact (h _).trans ((membership card x K).trans (forall_congr' fun i => (h _).symm))

theorem moveTests {c : G → Set A} (s : Stable c) (card : Nat.card G = n)
    (r : ℕ) (t : Test (Set A)) :
    contains r (combined (restrictColor (n := n) c)) 1 t = contains r c 1 t := by
  let e := decompose card
  have eq (x : Decomp G n) : contains r (combined (restrictColor c)) x t = contains r c (e x) t := by
    induction t generalizing x with
    | unit => rfl
    | mark u => simp only [contains,e,mergeColors s card]
    | join a b ia ib => rw [contains,contains,ia,ib]
    | branch a ih =>
      rw [contains,contains]
      apply Fintype.sum_equiv e.toEquiv
      intro y
      simp only [show e.toEquiv y = e y from rfl,← map_pow,e.injective.eq_iff,ih]
  simpa using eq 1

theorem fromCounts [Fintype A] (c : G → Set A) (d : H → Set A) (s : Stable c) (s' : Stable d)
    (card : Nat.card G = n) (card' : Nat.card H = n)
    (same : ∀ t, contains (rad n) c 1 t = contains (rad n) d 1 t) :
    ∃ β : G ≃ H, (∀ x (t : ℤ), β (x^t) = β x ^ t) ∧ ∀ x, c x = d (β x) := by
  let w (i : Ix n) := ∏ j ∈ n.primeFactors.erase i.val, j
  have de (i : Ix n) : rad n = i.val * w i := (Finset.mul_prod_erase _ (fun j => j) i.property).symm
  have co (i : Ix n) : i.val.Coprime (w i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hj
    exact (Nat.coprime_primes (isPrime i) (Nat.prime_of_mem_primeFactors h)).mpr ne.symm
  let D (i : Ix n) := max (degree (Part G i) i.val) (degree (Part H i) i.val)
  have kills {Z : Type} [CommGroup Z] [Fintype Z] (sz : Nat.card Z = n)
      (i : Ix n) (x : Part Z i) : x^(i.val^(n.factorization i.val+1)) = 1 := by
    rw [pow_succ,pow_mul,← partSize sz]
    rw [pow_card_eq_one',one_pow]
  have size (i : Ix n) : Fintype.card (Part G i) = Fintype.card (Part H i) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,partSize card,partSize card']
  obtain ⟨f,pow,h⟩ := rankComplement (B := fun i : Ix n => ↥(Part G i))
    (B' := fun i => ↥(Part H i)) (fun i => i.val) w (fun i => n.factorization i.val) D (rad n)
    isPrime Subtype.val_injective de co (fun i => primaryPart i) (fun i => primaryPart i)
    (restrictColor c) (restrictColor d) (restriction s) (restriction s')
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) (kills card) (kills card') size
    (fun i t u _ _ => by rw [moveTests s card,moveTests s' card',same])
  refine ⟨((decompose card).symm.toEquiv.trans f).trans (decompose card').toEquiv,?_,?_⟩
  · intro x t
    change decompose card' (f ((decompose card).symm (x^t))) =
      (decompose card' (f ((decompose card).symm x)))^t
    rw [map_zpow,pow,map_zpow]
  · intro x
    obtain ⟨z,rfl⟩ := (decompose card).surjective x
    change c (decompose card z) = d (decompose card' (f ((decompose card).symm (decompose card z))))
    rw [MulEquiv.symm_apply_apply,mergeColors s card,mergeColors s' card',h]
end TreeTests
#print axioms TreeTests.fromCounts
