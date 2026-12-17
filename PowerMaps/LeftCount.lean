import PowerMaps.LeftProfiles
namespace MarkerColumns
open GraphCount OrbitCounts
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)
variable [Fintype (Col D)] (Q : ℕ) (pos : 0 < Q)

def many (Q s : ℕ) := Q^s - 1 - s*(Q-1)
noncomputable def len (D : Set (ZMod q)) (l : Line q) := Nat.card (onLine D l)

theorem emptyMass : massOf (xKey (D := D)) (xWeight Q) (xKey (∅ : Set (Col D))) = 1 := by
  have e (s : Set (Col D)) : xKey s = xKey (∅ : Set (Col D)) ↔ s = ∅ :=
    ⟨fun h => by simpa [xKey] using congrArg Prod.fst h,fun h => by rw [h]⟩
  simp [massOf,e,xWeight]

theorem singleMass (c : Col D) : massOf (xKey (D := D)) (xWeight Q) (xKey {c}) = Q-1 := by
  simp [massOf,pin,xWeight]

include ne pos in
theorem longMass (l : Line q) :
    massOf (xKey (D := D)) (xWeight Q) (xKey (onLine D l)) = many Q (len D l) := by
  let L := onLine D l
  have point (s : Set (Col D)) :
      (if s ⊆ L then xWeight Q s else 0) =
       (if s = ∅ then xWeight Q s else 0) +
       (∑ i : L, if s = {i.val} then xWeight Q s else 0) +
       (if xKey s = xKey L then xWeight Q s else 0) := by
    have iffL : xKey s = xKey L ↔ s ⊆ L ∧ s.Nontrivial := lineKey u v ne l s
    simp only [iffL]
    by_cases sub : s ⊆ L
    · by_cases e : s = ∅
      · simp [e]
      by_cases t : s.Nontrivial
      · have z (i : L) : s ≠ {i.val} := fun h => Set.not_nontrivial_singleton (h ▸ t)
        change _ = _ + (if s ⊆ L ∧ s.Nontrivial then _ else _)
        simp [sub,e,t,z]
      obtain ⟨c,hc⟩ := Set.nonempty_iff_ne_empty.mpr e
      have k : s = {c} := Set.Subset.antisymm (fun j hj => by
        by_contra h; exact t ⟨j,hj,c,hc,h⟩) (Set.singleton_subset_iff.mpr hc)
      let j : L := ⟨c,sub hc⟩
      have a (i : L) : s = {i.val} ↔ j = i := by rw [k,Set.singleton_eq_singleton_iff]; exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      change _ = _ + (if s ⊆ L ∧ s.Nontrivial then _ else _)
      simp [a,sub,e,t]
    · have e : s ≠ ∅ := fun h => sub (by rw [h]; simp)
      have z (i : L) : s ≠ {i.val} := fun h => sub (by rw [h]; exact Set.singleton_subset_iff.mpr i.property)
      change _ = _ + (if s ⊆ L ∧ s.Nontrivial then _ else _)
      simp [sub,e,z]
  have h := subMass Q pos L
  simp_rw [point] at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset ↥L))] at h
  have f (i : L) : xWeight Q {i.val} = Q-1 := by simp [xWeight]
  have total : 1 + Nat.card L*(Q-1) + massOf (xKey (D := D)) (xWeight Q) (xKey L) = Q^Nat.card L := by
    simpa [massOf,f,Nat.card_eq_fintype_card,show xWeight Q (∅ : Set (Col D)) = 1 by simp [xWeight]] using! h
  change massOf (xKey (D := D)) (xWeight Q) (xKey L) = many Q (Nat.card L)
  unfold many
  omega

noncomputable def lost (D : Set (ZMod q)) [Fintype (Col D)] (Q : ℕ) :=
  Q^Fintype.card (Col D) - 1 - Fintype.card (Col D)*(Q-1) - ∑ l, many Q (len D l)

include ne pos in
theorem leftCount (d : ℕ) :
    profileProduct (xKey (D := D)) (xWeight Q) d =
    J d (Q-1)^Fintype.card (Col D) *
      ((∏ l, J d (many Q (len D l))) * J d (lost D Q)) := by
  have total := totalMass xKey (xWeight Q) (xName D) (xInj u v ne) (xCover u v ne)
  have sum : (∑ s : Set (Col D), xWeight Q s) = Q^Fintype.card (Col D) := by
    simpa [Nat.card_eq_fintype_card] using subMass Q pos (Set.univ : Set (Col D))
  rw [sum] at total
  simp only [Fintype.sum_sum_type,xName,emptyMass,singleMass,longMass u v ne Q pos,
    Fintype.card_unit,one_mul,Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  have rest : massOf (xKey (D := D)) (xWeight Q) (False,{1}) = lost D Q := by
    unfold lost
    omega
  have flag (l : Line q) : ¬(xKey (onLine D l)).1 := by
    obtain ⟨c,_,_,h,_⟩ := two u v ne l
    exact (Set.nonempty_of_mem h).ne_empty
  rw [byNames _ _ (xName D) (xInj u v ne) (xCover u v ne)]
  simp only [Fintype.prod_sum_type,xName,emptyMass,singleMass,longMass u v ne Q pos,rest,
    flag,↓reduceIte,Finset.prod_const,Finset.card_univ]
  simp [xKey]
end MarkerColumns
#print axioms MarkerColumns.leftCount
