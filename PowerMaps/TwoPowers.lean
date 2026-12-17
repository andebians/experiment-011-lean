import PowerMaps.Gamma
import PowerMaps.SylowParts
import PowerMaps.LiftTrees

namespace Reconstruction
open SemidirectProduct Primary TreeTests
open scoped Classical

variable {A B A' B' : Type} [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  (φ : B →* MulAut A) (ψ : B' →* MulAut A')

theorem fixedStable {X : Type} (k : X → A) : Stable (fun b => {x | φ b (k x) = k x}) := by
  intro s
  refine ⟨{ carrier := {b | ∀ x ∈ s, φ b (k x) = k x}
            one_mem' := by intro x _; simp
            mul_mem' := ?_
            inv_mem' := ?_ },?_⟩
  · intro b c hb hc x hx
    rw [map_mul]
    change φ b (φ c (k x)) = k x
    rw [hc x hx,hb x hx]
  · intro b hb x hx
    apply (φ b).injective
    change (φ b * φ b⁻¹) (k x) = φ b (k x)
    rw [← map_mul,mul_inv_cancel,map_one,hb x hx]; rfl
  · exact fun _ => ⟨fun h _ hx => h hx,fun h _ hx => h _ hx⟩

variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

/-- Two radical powers suffice for split extensions with matching coprime abelian factors. -/
theorem twoPowers (ma : Fintype.card A = Fintype.card A') (nb : Fintype.card B = Fintype.card B')
    (cop : (Fintype.card A).Coprime (Fintype.card B))
    (f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'))
    (u : ∀ x, f (x ^ rad (Fintype.card A)) = f x ^ rad (Fintype.card A))
    (v : ∀ x, f (x ^ rad (Fintype.card B)) = f x ^ rad (Fintype.card B)) :
    ∃ g : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'), ∀ x (t : ℤ), g (x^t) = g x ^ t := by
  classical
  have cop' : (Fintype.card A').Coprime (Fintype.card B') := by rwa [← ma,← nb]
  have a' (x : A') : x ^ Fintype.card A = 1 := by rw [ma,pow_card_eq_one]
  have b' (x : B') : x ^ Fintype.card B = 1 := by rw [nb,pow_card_eq_one]
  have one : f 1 = 1 := (Primary.recover cop Fintype.card_ne_zero Fintype.card_ne_zero
    (PowerIncidence.exponent φ (fun _ => pow_card_eq_one) (fun _ => pow_card_eq_one))
    (PowerIncidence.exponent ψ a' b') f u v).1
  obtain ⟨α,ha,pow,tors,col⟩ := Primary.colors cop Fintype.card_ne_zero Fintype.card_ne_zero
    (fun _ => pow_card_eq_one) (fun _ => pow_card_eq_one) a' b' f u v
  have ao : α 1 = 1 := by
    have h := ha 1
    rw [map_one,one] at h
    exact inl_injective (φ := ψ) (h.symm.trans (map_one _).symm)
  let c (b : B) := {x : A | φ b x = x}
  let d (b : B') := {x : A | ψ b (α x) = α x}
  have same (t : Test (Set A)) :
      contains (rad (Fintype.card B)) c 1 t = contains (rad (Fintype.card B)) d 1 t := by
    have h := liftCounts φ cop ψ cop' _ α f (fun y => (tors y).trans (by rw [nb])) v col t 1 (one_pow _)
    rw [one] at h
    exact h
  obtain ⟨β,allB,matched⟩ := fromCounts c d (fixedStable φ id) (fixedStable ψ α)
    Nat.card_eq_fintype_card (Nat.card_eq_fintype_card.trans nb.symm) same
  exact KernelIso.assemble φ cop ψ cop' α β ao pow allB
    (fun b x => Set.ext_iff.mp (matched b) x)
end Reconstruction
#print axioms Reconstruction.twoPowers
