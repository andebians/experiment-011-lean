import PowerMaps.Secants
namespace MarkerColumns
open GraphCount OrbitCounts
open scoped Classical
variable {X I T : Type} [Fintype X] [Fintype I]

noncomputable def massOf (k : X → Prop × T) (w : X → ℕ) (t : Prop × T) :=
  ∑ x, if k x = t then w x else 0

theorem byNames (k : X → Prop × T) (w : X → ℕ) (m : I → Prop × T)
    (inj : Function.Injective m) (cover : ∀ x, ∃ i, m i = k x) (d : ℕ) :
    profileProduct k w d = ∏ i, if (m i).1 then 1 else J d (massOf k w (m i)) := by
  let f (t : Prop × T) := if t.1 then 1 else J d (massOf k w t)
  change (∏ t ∈ Finset.univ.image k, f t) = ∏ i, f (m i)
  rw [← Finset.prod_image (f := f) inj.injOn]
  apply Finset.prod_subset
  · intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨i,e⟩ := cover x
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩
  · intro t _ ht
    have h (x : X) : k x ≠ t := fun e => ht (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩)
    simp [f,massOf,h,J]

theorem totalMass (k : X → Prop × T) (w : X → ℕ) (m : I → Prop × T)
    (inj : Function.Injective m) (cover : ∀ x, ∃ i, m i = k x) :
    ∑ i, massOf k w (m i) = ∑ x, w x := by
  unfold massOf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨i,h⟩ := cover x
  simp [← h,inj.eq_iff]

variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)

theorem pin {s : Set (Col D)} (i : Col D) : xKey s = xKey {i} ↔ s = {i} := by
  refine ⟨fun h => ?_,fun e => congrArg xKey e⟩
  have small : s ⊆ {i} := by
    intro j hj
    by_contra hj'
    obtain ⟨b,_,a,e⟩ := separates i j (Ne.symm hj')
    have z : b ∈ (xKey s).2 := by rw [h]; simpa [xKey] using a
    exact e (z j hj)
  have non : s ≠ ∅ := by
    intro e
    have := congrArg Prod.fst h
    simp [xKey,e] at this
  obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr non
  exact Set.Subset.antisymm small (Set.singleton_subset_iff.mpr ((show j = i from small hj) ▸ hj))

theorem killed {s : Set (Col D)} {c d : Col D} (n : c ≠ d) (a : c ∈ s) (b : d ∈ s)
    (y : Normal q) (hy : y ≠ 1) (z : y ∈ (xKey s).2) :
    ∃ t, t ≠ 0 ∧ y = rep (through c d) t ∧ s ⊆ onLine D (through c d) := by
  obtain ⟨l,t,ht,rfl⟩ := classify y hy c (z c a)
  have sub : s ⊆ onLine D l := fun i hi => (repOn l ht i).mp (z i hi)
  rw [throughEq l c d n (sub a) (sub b)]
  exact ⟨t,ht,rfl,sub⟩

include ne in
theorem lineKey (l : Line q) (s : Set (Col D)) :
    xKey s = xKey (onLine D l) ↔ s ⊆ onLine D l ∧ s.Nontrivial := by
  obtain ⟨c,d,n,a,b⟩ := two u v ne l
  constructor
  · intro h
    have z : rep l 1 ∈ (xKey s).2 := by
      rw [h]
      exact fun i hi => (repOn l one_ne_zero i).mpr hi
    refine ⟨fun i hi => (repOn l one_ne_zero i).mp (z i hi),?_⟩
    have pos : s.Nonempty := by
      by_contra! e
      have f := congrArg Prod.fst h
      simp [xKey,e,(Set.nonempty_of_mem a).ne_empty] at f
    obtain ⟨i,hi⟩ := pos
    by_contra bad
    have e : s = {i} := Set.Subset.antisymm (fun j hj => by
      by_contra hj'; exact bad ⟨j,hj,i,hi,hj'⟩) (Set.singleton_subset_iff.mpr hi)
    have t := (pin i).mp (h.symm.trans (congrArg xKey e))
    rw [t] at a b
    exact n ((Set.mem_singleton_iff.mp a).trans (Set.mem_singleton_iff.mp b).symm)
  · rintro ⟨sub,i,hi,j,hj,ij⟩
    apply Prod.ext
    · simp [xKey,(Set.nonempty_of_mem hi).ne_empty,(Set.nonempty_of_mem a).ne_empty]
    apply Set.ext
    intro y
    refine ⟨fun z => ?_,fun z t ht => z t (sub ht)⟩
    by_cases e : y = 1
    · intro t _
      rw [e]; cases t <;> simp [dot]
    obtain ⟨k,hk,rfl,_⟩ := killed ij hi hj y e z
    rw [throughEq l i j ij (sub hi) (sub hj)]
    exact fun t ht => (repOn l hk t).mpr ht

end MarkerColumns
