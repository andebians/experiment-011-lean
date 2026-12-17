import PowerMaps.Signatures
namespace MarkerColumns
open scoped Classical
open SemidirectProduct GraphCount PowerIncidence RowCount
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
  {D E : Set (ZMod q)} {χ : ZMod q → K} {S : Set ℤ}
  {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
  (cop : p.Coprime q) (faith : ∀ x, χ x = 1 ↔ x = 0) (a : Acts χ φ) (b : Acts χ ψ)
  (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)

theorem finiteCol (D : Set (ZMod q)) : Finite (Col D) := by
  let r : ZMod q ⊕ ZMod q ⊕ D → Col D
    | .inl i => .X i
    | .inr (.inl j) => .Y j
    | .inr (.inr d) => .Z d
  apply Finite.of_surjective r
  intro c
  cases c with
  | X i => exact ⟨.inl i,rfl⟩
  | Y i => exact ⟨.inr (.inl i),rfl⟩
  | Z i => exact ⟨.inr (.inr i),rfl⟩

include cop in
theorem orders (D : Set (ZMod q)) [Fintype (Col D)] :
    (Fintype.card (Kernel D K)).Coprime (Fintype.card (Normal q)) := by
  have P : IsPGroup p (Kernel D K) := fun x => ⟨1,by rw [pow_one,expK]⟩
  have Q : IsPGroup q (Normal q) := fun x => ⟨1,by rw [pow_one,expN]⟩
  obtain ⟨u,hu⟩ := IsPGroup.iff_card.mp P
  obtain ⟨v,hv⟩ := IsPGroup.iff_card.mp Q
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hu,hv]
  exact cop.pow u v

include cop faith a b in
theorem encode (d e : D) (ne : d ≠ e) (z : Bool × Rows D E) :
    ∃ l : Matches φ ψ p S, follows l z := by
  classical
  let := finiteCol D
  let := Fintype.ofFinite (Col D)
  let := finiteCol E
  let := Fintype.ofFinite (Col E)
  let s := orient z
  obtain ⟨t,ht⟩ := dualRows d e ne z
  let k : Kernel D K ≃* Kernel E K := ⟨s.arrowCongr (Equiv.refl _),fun _ _ => rfl⟩
  have fixed (x : Normal q) (u : Kernel D K) : φ x u = u ↔ ψ (t x) (k u) = k u := by
    rw [supported faith a,supported faith b]
    have atS (i : Col D) : k u (s i) = u i := by
      change u (s.symm (s i)) = u i
      rw [s.symm_apply_apply]
    constructor
    · intro h i
      obtain ⟨j,rfl⟩ := s.surjective i
      rw [atS]
      exact fun hn => (ht x j).mp (h j hn)
    · intro h i hi
      exact (ht x i).mpr (h (s i) (by rw [atS]; exact hi))
  obtain ⟨f,h,r⟩ := Reconstruction.reconstructRight φ ψ (orders cop D) k t.toEquiv fixed
    (orders cop E) (fun x n => map_zpow t x n)
  obtain ⟨l,hl⟩ := axes (S := S) cop f h
  refine ⟨l,fun i y => ?_⟩
  rw [hl,r]
  exact ht _ _

include cop faith a b hp hq in
theorem countSignatures [Fintype E] (big : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) :
    classes (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) p q S =
      2*q*Nat.card (Transport D E) := by
  classical
  choose f hf using encode (S := S) cop faith a b d e ne
  let u (z : Bool × Rows D E) := Set.rangeFactorization signature (f z)
  rw [← RowCount.count d e ne]
  symm
  apply Nat.card_congr (Equiv.ofBijective u _)
  constructor
  · intro z w h
    exact (sigIff cop faith b hp hq (hf z) (hf w)).mp (congrArg Subtype.val h)
  · rintro ⟨_,l,rfl⟩
    obtain ⟨z,h⟩ := decode cop faith a b hp hq big small l
    exact ⟨z,Subtype.ext ((sigIff cop faith b hp hq (hf z) h).mpr rfl)⟩
end MarkerColumns
#print axioms MarkerColumns.countSignatures
