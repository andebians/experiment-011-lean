import PowerMaps.SignatureCount
namespace GraphCount
open scoped Classical
open OrbitCounts

noncomputable def profileProduct {X T : Type} [Fintype X] (k : X → Prop × T) (w : X → ℕ) (d : ℕ) :=
  ∏ t ∈ Finset.univ.image k, if t.1 then 1 else J d (∑ x, if k x = t then w x else 0)

theorem profileCount {G X T : Type} [Group G] [Finite G] [Fintype X] {p q : ℕ}
    [Fintype (Labels G p q)] (f : Axis G p → X) (k : X → Prop × T) (w : X → ℕ)
    (fib : ∀ i, Nat.card {x // f x = i} = w i)
    (eq : ∀ x y, label q x = label q y ↔ k (f x) = k (f y))
    (flag : ∀ x, (k (f x)).1 = (x.val = 1)) (d : ℕ) :
    weight G p q d = profileProduct k w d := by
  classical
  let := Fintype.ofFinite (Axis G p)
  let U := Finset.univ.image k
  have card (t : Prop × T) : (∑ i, if k i = t then w i else 0) =
      Nat.card {x : Axis G p // k (f x) = t} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
      ← Fintype.sum_fiberwise f (fun x => if k (f x) = t then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← fib i,Nat.card_eq_fintype_card]
    have r (x : {x // f x = i}) : f x.val = i := x.property
    by_cases h : k i = t <;> simp [r,h]
  have pick (l : Labels G p q) : ∃ x : Axis G p, label q x = l.val := l.property
  choose rep hr using pick
  let e (l : Labels G p q) : ↥U := ⟨k (f (rep l)),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have he (l : Labels G p q) (x : Axis G p) : key q x = l ↔ k (f x) = (e l).val := by
    change key q x = l ↔ k (f x) = k (f (rep l))
    rw [← eq,hr]
    exact Subtype.ext_iff
  have inj : Function.Injective e := by
    intro l j h
    have a : key q (rep l) = l := Subtype.ext (hr l)
    exact a.symm.trans ((he j _).mpr (congrArg Subtype.val h))
  unfold weight profileProduct
  rw [← Finset.prod_coe_sort (Finset.univ.image k)]
  apply Fintype.prod_of_injective e inj
  · intro t ht
    have em : IsEmpty {x : Axis G p // k (f x) = t.val} := by
      refine ⟨fun x => ht ⟨key q x.val,Subtype.ext ?_⟩⟩
      exact ((he _ _).mp rfl).symm.trans x.property
    rw [card]
    simp [J]
  · intro l
    have a : (e l).val.1 = l.val.1 := (flag (rep l)).trans (congrArg Prod.fst (hr l))
    have b : Block l ≃ {x : Axis G p // k (f x) = (e l).val} :=
      (Equiv.refl _).subtypeEquiv (he l)
    rw [a,card,Nat.card_congr b]
end GraphCount
#print axioms GraphCount.profileCount
