import Mathlib
namespace TreeTests
variable {G X : Type} [CommGroup G]

def meetList (f : X → Subgroup G) : List X → Subgroup G
  | [] => ⊤
  | a :: l => f a ⊓ meetList f l

theorem meetMem (f : X → Subgroup G) (l : List X) (x : G) :
    x ∈ meetList f l ↔ ∀ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [meetList]
  | cons a l ih => simp [meetList,ih]

variable {p : ℕ} [hp : Fact p.Prime] [Finite G]

theorem shortMeet (P : IsPGroup p G) (f : X → Subgroup G) (l : List X)
    (K : Subgroup G) (a : ℕ) (size : Nat.card K = p^a) :
    ∃ u : List X, u ⊆ l ∧ u.length ≤ a ∧ K ⊓ meetList f u = K ⊓ meetList f l := by
  classical
  induction a using Nat.strong_induction_on generalizing K with
  | h a ih =>
    by_cases h : ∀ x ∈ l, K ≤ f x
    · refine ⟨[],List.nil_subset _,by simp,?_⟩
      have e : K ≤ meetList f l := fun x hx => (meetMem f l x).mpr fun y hy => h y hy hx
      simp [meetList,inf_eq_left.mpr e]
    push Not at h
    obtain ⟨x,hx,hk⟩ := h
    let L := K ⊓ f x
    obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp (P.to_subgroup L)
    have lt : b < a := by
      apply (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp
      rw [← hb,← size]
      let := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion (show L ≤ K from inf_le_left))
        (Subgroup.inclusion_injective _)
      intro sur
      apply hk
      intro y hy
      obtain ⟨z,hz⟩ := sur ⟨y,hy⟩
      exact (show z.val = y from congrArg Subtype.val hz) ▸ z.property.2
    obtain ⟨u,hu,bd,eq⟩ := ih b lt L hb
    refine ⟨x::u,List.cons_subset.mpr ⟨hx,hu⟩,by simp; omega,?_⟩
    have le : meetList f l ≤ f x := fun y hy => (meetMem f l y).mp hy x hx
    rw [meetList,← inf_assoc,show K ⊓ f x = L from rfl,eq]
    unfold L
    rw [inf_assoc,inf_eq_right.mpr le]
end TreeTests
#print axioms TreeTests.shortMeet
