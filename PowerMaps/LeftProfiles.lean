import PowerMaps.Names
namespace MarkerColumns
open GraphCount OrbitCounts Col Line
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)

abbrev LX (D : Set (ZMod q)) := Unit ⊕ Col D ⊕ Line q ⊕ Unit
def xName (D : Set (ZMod q)) : LX D → Prop × Set (Normal q)
  | .inl _ => xKey (∅ : Set (Col D))
  | .inr (.inl c) => xKey {c}
  | .inr (.inr (.inl l)) => xKey (onLine D l)
  | .inr (.inr (.inr _)) => (False,{1})

include ne in
theorem xCover (s : Set (Col D)) : ∃ i, xName D i = xKey s := by
  by_cases h : s = ∅
  · exact ⟨.inl (),by rw [h]; rfl⟩
  obtain ⟨c,a⟩ := Set.nonempty_iff_ne_empty.mpr h
  by_cases single : s = {c}
  · exact ⟨.inr (.inl c),by rw [single]; rfl⟩
  have : ∃ d ∈ s, c ≠ d := by
    by_contra! e
    exact single (Set.Subset.antisymm (fun d hd => Set.mem_singleton_iff.mpr (e d hd).symm)
      (Set.singleton_subset_iff.mpr a))
  obtain ⟨d,b,n⟩ := this
  by_cases z : ∃ y ∈ (xKey s).2, y ≠ 1
  · obtain ⟨y,t,hy⟩ := z
    obtain ⟨_,_,_,sub⟩ := killed n a b y hy t
    exact ⟨.inr (.inr (.inl (through c d))),((lineKey u v ne _ _).mpr ⟨sub,c,a,d,b,n⟩).symm⟩
  push Not at z
  refine ⟨.inr (.inr (.inr ())),Prod.ext (by simp [xName,xKey,h]) (Set.ext fun y => ?_)⟩
  exact ⟨fun e i _ => by rw [show y = 1 from e]; cases i <;> simp [dot],z y⟩

include ne in
theorem xInj : Function.Injective (xName D) := by
  have z (l : Line q) : xKey (onLine D l) ≠ (False,{1}) := by
    intro h
    have m : rep l 1 ∈ (xKey (onLine D l)).2 := fun i hi => (repOn l one_ne_zero i).mpr hi
    rw [h] at m
    exact repNe l one_ne_zero m
  have t (i : Col D) : xKey {i} ≠ (False,{1}) := by
    have : ∃ j : Col D, i ≠ j := by cases i with
      | X _ => exact ⟨Y 0,by simp⟩
      | _ => exact ⟨X 0,by simp⟩
    obtain ⟨j,hj⟩ := this
    obtain ⟨b,hb,k,_⟩ := separates i j hj
    intro h
    have m : b ∈ (xKey {i}).2 := by simpa [xKey] using k
    rw [h] at m
    exact hb m
  have lne (l : Line q) (i : Col D) : xKey {i} ≠ xKey (onLine D l) := by
    intro h
    exact Set.not_nontrivial_singleton ((lineKey u v ne l _).mp h).2
  have nz (l : Line q) : xKey (∅ : Set (Col D)) ≠ xKey (onLine D l) := by
    intro h
    exact Set.not_nontrivial_empty ((lineKey u v ne l _).mp h).2
  have eq (l m : Line q) (e : xKey (onLine D l) = xKey (onLine D m)) : l = m :=
    lineInj u v ne (Set.Subset.antisymm ((lineKey u v ne _ _).mp e).1
      ((lineKey u v ne _ _).mp e.symm).1)
  have ez : xKey (∅ : Set (Col D)) ≠ (False,{1}) := by simp [xKey]
  have es (i : Col D) : xKey (∅ : Set (Col D)) ≠ xKey {i} := by simp [pin]
  rintro (_|c|l|_) (_|d|m|_) h <;> simp only [xName] at h <;>
    first | rfl | exact False.elim (z _ h) | exact False.elim (z _ h.symm) |
      exact False.elim (t _ h) | exact False.elim (t _ h.symm) |
      exact False.elim (lne _ _ h) | exact False.elim (lne _ _ h.symm) |
      exact False.elim (nz _ h) | exact False.elim (nz _ h.symm) |
      exact False.elim (ez h) | exact False.elim (ez h.symm) |
      exact False.elim (es _ h) | exact False.elim (es _ h.symm) |
      simp [eq _ _ h] | simp [Set.singleton_injective ((pin _).mp h)]

variable [Fintype (Col D)]
omit [Fact q.Prime] in
theorem subMass (Q : ℕ) (pos : 0 < Q) (L : Set (Col D)) :
    (∑ s : Set (Col D), if s ⊆ L then xWeight Q s else 0) = Q ^ Nat.card L := by
  let f (i : Col D) (b : Prop) := if b then (if i ∈ L then Q-1 else 0) else 1
  have h (s : Set (Col D)) : (∏ i, f i (s i)) = if s ⊆ L then xWeight Q s else 0 := by
    split
    · next a =>
      apply Finset.prod_congr rfl
      intro i _
      by_cases b : i ∈ s
      · simp [f,show s i from b,b,a b]
      · simp [f,show ¬s i from b,b]
    · next a =>
      obtain ⟨i,b,c⟩ := Set.not_subset.mp a
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,show s i from b,c])
  simp_rw [← h]
  have eq : (∑ s : Set (Col D), ∏ i, f i (s i)) = ∏ i, ∑ b, f i b := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (show Set (Col D) ≃ (Col D → Prop) from Equiv.refl _) _ _ (fun _ => rfl)
  rw [eq]
  have step (i) : (∑ b, f i b) = if i ∈ L then Q else 1 := by
    by_cases hi : i ∈ L <;> simp [f,hi]; omega
  simp_rw [step]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,one_pow,mul_one,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
end MarkerColumns
