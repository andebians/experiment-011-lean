import PowerMaps.Separation
namespace TreeTests
open scoped Classical
variable {A G : Type} [CommGroup G]

private theorem invariant {c : G → Set A} (s : Stable c) (a z : G)
    (h : Subgroup.zpowers z = Subgroup.zpowers a) : c z = c a := by
  have mono (x y : G) (e : Subgroup.zpowers x = Subgroup.zpowers y) : c x ⊆ c y := by
    obtain ⟨H,k⟩ := s (c x)
    apply (k y).mpr
    apply Subgroup.zpowers_le.mp
    rw [← e]
    exact Subgroup.zpowers_le.mpr ((k x).mp Set.Subset.rfl)
  exact Set.Subset.antisymm (mono z a h) (mono a z h.symm)

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {B B' : I → Type} [∀ i, CommGroup (B i)] [∀ i, CommGroup (B' i)]
  [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (B' i)]

theorem complement (p w N D : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (tests : ∀ i (t u : Test (Set A)), allowed (D i/p i) (N i+1) ((D i-1)/(p i-1)) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x) := by
  have one (i : I) : ∃ f : B i ≃ B' i, (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, c i x = d i (f x) := by
    have : Fact (p i).Prime := ⟨prime i⟩
    apply allPrimary (P i) (P' i) (cop i) (c i) (d i) (invariant (stab i))
      (invariant (stab' i)) (high i) (high' i) (kill i) (kill' i) (size i)
    intro t ht
    apply exactCounts
    intro u hu
    rw [← decomp i, extract p prime inj P c stab V u i, extract p prime inj P' d stab' V u i,
      tests i t u ht hu]
  choose e he hc using one
  refine ⟨Equiv.piCongrRight e,fun x n => funext fun i => he i (x i) n,fun x => ?_⟩
  ext a
  exact forall_congr' fun i => by rw [hc i]; rfl
end TreeTests
#print axioms TreeTests.complement
