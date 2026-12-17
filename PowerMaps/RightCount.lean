import PowerMaps.RightProfiles
namespace MarkerColumns
open GraphCount OrbitCounts
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)
variable [Fintype (Col D)] (Q : ℕ)

theorem yMass (L : Set (Col D)) :
    massOf (yKey D) (yWeight D Q) (False,L) =
      Nat.card {x // yKey D x = (False,L)} * Q^(Fintype.card (Col D)-Nat.card L) := by
  rw [← asCard]
  unfold massOf
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split
  · next h =>
    have e : {c : Col D | dot x c = 0} = L := congrArg Prod.snd h
    rw [one_mul,← e,Nat.card_eq_fintype_card,Fintype.card_subtype]
    unfold yWeight
    rw [Finset.prod_ite,Finset.prod_const,one_pow,one_mul,Finset.prod_const]
    congr 1
    have k := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c : Col D => dot x c = 0)
    rw [Finset.card_univ] at k
    rw [add_comm] at k
    convert (Nat.sub_eq_of_eq_add k.symm).symm using 1
    congr 2
  · simp

include ne in
theorem rightCount (d : ℕ) :
    profileProduct (yKey D) (yWeight D Q) d =
    (∏ l, J d ((q-1)*Q^(Fintype.card (Col D)-Nat.card (onLine D l)))) *
      J d ((q-2)*(q-1)*Q^Fintype.card (Col D)) := by
  rw [byNames _ _ (yName D) (yInj u v ne) (yCover D)]
  have flag : (yKey D 1).1 := rfl
  simp only [Fintype.prod_sum_type,yName,flag,↓reduceIte,yMass,raySize u v ne,noRay u v ne,
    Finset.prod_const,Finset.card_univ,Fintype.card_unit,pow_one,one_mul]
  simp
end MarkerColumns
#print axioms MarkerColumns.rightCount
