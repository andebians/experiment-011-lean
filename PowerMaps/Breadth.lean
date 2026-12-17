import PowerMaps.Narrow
namespace TreeTests
open scoped Classical
variable {G X : Type} [CommGroup G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private theorem dualDegree (n : ℕ) : degree G n = (powMonoidHom (α := G) n).range.index := by
  let f := powMonoidHom (α := G) n
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  unfold degree
  rw [mul_comm _ (Nat.card f.range)] -- reverse the first product below
  change Nat.card f.range * Nat.card f.ker = f.range.index * Nat.card f.range
  rw [mul_comm,← Subgroup.index_ker f,f.ker.card_mul_index,Subgroup.index_ker,
    mul_comm,f.range.card_mul_index]

theorem quotientDegree (S : Subgroup G) (n : ℕ) : degree (G ⧸ S) n ≤ degree G n := by
  rw [dualDegree,dualDegree,← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective S)]
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  apply Subgroup.index_dvd_of_le
  rintro _ ⟨x,rfl⟩
  exact ⟨QuotientGroup.mk' S x,(map_pow (QuotientGroup.mk' S) x n).symm⟩

theorem breadth (P : IsPGroup p G) (f : X → Subgroup G) (l : List X) :
    ∃ u : List X, u ⊆ l ∧ u.length ≤ Nat.log p (degree G p) ∧ meetList f u = meetList f l := by
  let S := meetList f l
  let π := QuotientGroup.mk' S
  let g (x : X) := (f x).map π
  let K := (powMonoidHom (α := G ⧸ S) p).ker
  have Q := P.to_quotient S
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp (Q.to_subgroup K)
  obtain ⟨u,sub,bd,eq⟩ := shortMeet Q g l K a ha
  refine ⟨u,sub,bd.trans (Nat.le_log_of_pow_le hp.out.one_lt
    (ha.symm.le.trans (quotientDegree S p))),le_antisymm ?_ ?_⟩
  · have zero (x : G ⧸ S) (hx : x ∈ meetList g l) : x = 1 := by
      obtain ⟨z,rfl⟩ := (QuotientGroup.mk'_surjective S) x
      apply (QuotientGroup.eq_one_iff z).mpr
      apply (meetMem f l z).mpr
      intro t ht
      have le : π.ker ≤ f t := by
        rw [show π.ker = S from QuotientGroup.ker_mk' S]
        exact fun w hw => (meetMem f l w).mp hw t ht
      have h : z ∈ (g t).comap π := (meetMem g l _).mp hx t ht
      rwa [show (g t).comap π = f t from Subgroup.comap_map_eq_self le] at h
    have back (x : G ⧸ S) (hx : x ∈ meetList g u) (i : ℕ) (hi : x^(p^i) = 1) : x = 1 := by
      induction i generalizing x with
      | zero => simpa using hi
      | succ i ih =>
        rw [pow_succ',pow_mul] at hi
        have h : x ∈ K ⊓ meetList g u := ⟨ih _ ((meetList g u).pow_mem hx p) hi,hx⟩
        rw [eq] at h
        exact zero _ h.2
    intro z hz
    have h : π z ∈ meetList g u := (meetMem g u _).mpr fun t ht =>
      Subgroup.mem_map_of_mem π ((meetMem f u _).mp hz t ht)
    obtain ⟨i,hi⟩ := Q (π z)
    exact (QuotientGroup.eq_one_iff z).mp (back _ h i hi)
  · exact fun z hz => (meetMem f u z).mpr fun t ht => (meetMem f l z).mp hz t (sub ht)
end TreeTests
#print axioms TreeTests.breadth
