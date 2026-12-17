import PowerMaps.QuotientCount
namespace GraphCount
variable {H : Type} [Group H] {p q : ℕ} {S : Set ℤ}

abbrev Labels (H : Type) [Group H] (p q : ℕ) := Set.range (label (H := H) (p := p) q)
def key (q : ℕ) (x : Axis H p) : Labels H p q := ⟨label q x,x,rfl⟩
abbrev Block (l : Labels H p q) := {x : Axis H p // key q x = l}
abbrev LocalMaps (S : Set ℤ) (l : Labels H p q) :=
  {e : Equiv.Perm (Block l) // ∀ x z, ∀ n ∈ S, z.val.val = x.val.val ^ n →
    (e z).val.val = (e x).val.val ^ n}

theorem invariant (pr : p.Prime) (x z : Axis H p) (n : ℤ)
    (hn : ¬ (p : ℤ) ∣ n) (eq : z.val = x.val ^ n) : key q z = key q x := by
  have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using pr)
  obtain ⟨u,v,h⟩ := prime.coprime_iff_not_dvd.mpr hn
  have rev : z.val ^ v = x.val := by
    rw [eq,← zpow_mul,mul_comm n,show v*n = 1-u*p by linear_combination h,
      zpow_sub,mul_comm u,zpow_mul,zpow_natCast,x.property,one_zpow,inv_one,mul_one,zpow_one]
  apply Subtype.ext
  change label q z = label q x
  apply Prod.ext
  · change (z.val = 1) = (x.val = 1)
    exact propext ⟨fun e => by rw [← rev,e,one_zpow],fun e => by rw [eq,e,one_zpow]⟩
  · ext y
    change Commute z.val y.val ↔ Commute x.val y.val
    exact ⟨fun e => rev ▸ e.zpow_left v,fun e => eq.symm ▸ e.zpow_left n⟩

def restrictBlock (e : Internal H p q S) (l : Labels H p q) : LocalMaps S l :=
  ⟨e.val.subtypeEquiv (fun x => show key q x = l ↔ key q (e.val x) = l by
    rw [show key q (e.val x) = key q x from Subtype.ext (e.property.1 x)]),
    fun x z n hn hz => e.property.2 _ _ n hn hz⟩

theorem splitClasses (pr : p.Prime) :
    Function.Bijective (restrictBlock (H := H) (p := p) (q := q) (S := S)) := by
  constructor
  · intro e f h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact congrArg (fun g : ∀ l : Labels H p q, LocalMaps S l =>
      ((g (key q x)).val ⟨x,rfl⟩).val) h
  intro g
  let E := Equiv.sigmaFiberEquiv (key (H := H) (p := p) q)
  let e := E.symm.trans ((Equiv.sigmaCongrRight fun l => (g l).val).trans E)
  have step (l : Labels H p q) (x : Block l) : e x.val = ((g l).val x).val := by
    obtain ⟨x,rfl⟩ := x
    rfl
  have fix (x : Axis H p) : label q (e x) = label q x :=
    congrArg Subtype.val (((g (key q x)).val ⟨x,rfl⟩).property)
  have ok (x z : Axis H p) (n : ℤ) (hn : n ∈ S) (hz : z.val = x.val ^ n) :
      (e z).val = (e x).val ^ n := by
    by_cases h : (p : ℤ) ∣ n
    · obtain ⟨k,rfl⟩ := h
      have one : (e z).val = 1 ↔ z.val = 1 := Iff.of_eq (congrArg Prod.fst (fix z))
      rw [zpow_mul,zpow_natCast,(e x).property,one_zpow,one,hz,zpow_mul,zpow_natCast,x.property,one_zpow]
    · let u : Block (key q x) := ⟨x,rfl⟩
      let v : Block (key q x) := ⟨z,invariant pr x z n h hz⟩
      change (e v.val).val = (e u.val).val ^ n
      rw [step,step]
      exact (g _).property u v n hn hz
  refine ⟨⟨e,fix,ok⟩,funext fun l => Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)⟩
  exact step l x

theorem product [Finite H] [Fintype (Labels H p q)] (pr : p.Prime) :
    Nat.card (Internal H p q S) = ∏ l : Labels H p q, Nat.card (LocalMaps S l) := by
  rw [Nat.card_congr (Equiv.ofBijective restrictBlock (splitClasses pr)),Nat.card_pi]
end GraphCount
#print axioms GraphCount.product

namespace GraphCount
theorem formula {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p q : ℕ} {S : Set ℤ} [Fintype (Labels H p q)] [Fintype (Labels H q p)]
    (pr : p.Prime) (qr : q.Prime) (cop : p.Coprime q) (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)
    (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1) :
    Nat.card (Full G H S) = classes G H p q S *
      ((∏ l : Labels H p q, Nat.card (LocalMaps S l)) *
       (∏ l : Labels H q p, Nat.card (LocalMaps S l))) := by
  rw [factor cop hp hq a b,product pr,product qr]
end GraphCount
#print axioms GraphCount.formula
