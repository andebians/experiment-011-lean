import PowerMaps.GraphCount
namespace GraphCount
variable {G H : Type} [Group G] [Group H] {p q : ℕ} {S : Set ℤ}

def label (q : ℕ) (x : Axis H p) : Prop × Set (Axis H q) :=
  (x.val = 1, {y | Commute x.val y.val})

def signature (f : Sides G H p q S) :=
  (label q ∘ f.val.1, label p ∘ f.val.2)

abbrev Internal (H : Type) [Group H] (p q : ℕ) (S : Set ℤ) :=
  {e : Equiv.Perm (Axis H p) // (∀ x, label q (e x) = label q x) ∧
    ∀ x z, ∀ n ∈ S, z.val = x.val ^ n → (e z).val = (e x).val ^ n}

private theorem same (e : Internal H p q S) (x : Axis H p) (y : Axis H q) :
    Commute (e.val x).val y.val ↔ Commute x.val y.val :=
  Set.ext_iff.mp (congrArg Prod.snd (e.property.1 x)) y

private theorem move {r : ℕ} (f g : Axis G p ≃ Axis H p)
    (h : label r ∘ g = label r ∘ f)
    (hf : ∀ x z, ∀ n ∈ S, z.val = x.val ^ n → (f z).val = (f x).val ^ n)
    (hg : ∀ x z, ∀ n ∈ S, z.val = x.val ^ n → (g z).val = (g x).val ^ n) :
    ∃ e : Internal H p r S, f.trans e.val = g := by
  refine ⟨⟨f.symm.trans g,?_,?_⟩,by ext x; simp⟩
  · intro x
    simpa using congrFun h (f.symm x)
  intro x z n hn hz
  apply hg _ _ n hn
  let t : Axis G p := ⟨(f.symm x).val ^ n,by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,(f.symm x).property,one_zpow]⟩
  have eq : f t = z := Subtype.ext (by rw [hf (f.symm x) t n hn rfl, f.apply_symm_apply,hz])
  rw [← eq,f.symm_apply_apply]

noncomputable def classes (G H : Type) [Group G] [Group H] (p q : ℕ) (S : Set ℤ) :=
  Nat.card (Set.range (signature (G := G) (H := H) (p := p) (q := q) (S := S)))

theorem factor [Finite G] [Finite H] (cop : p.Coprime q)
    (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)
    (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1) :
    Nat.card (Full G H S) =
      classes G H p q S * (Nat.card (Internal H p q S) * Nat.card (Internal H q p S)) := by
  classical
  rw [count cop hp hq a b,← Nat.card_prod]
  let C := Sides G H p q S
  let L := Internal H p q S × Internal H q p S
  let s := Set.rangeFactorization (signature (G := G) (H := H) (p := p) (q := q) (S := S))
  let T := Set.range (signature (G := G) (H := H) (p := p) (q := q) (S := S))
  let := Fintype.ofFinite T
  change Nat.card C = Nat.card T * Nat.card L
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv s),Nat.card_sigma]
  have fib (t : T) : Nat.card {f : C // s f = t} = Nat.card L := by
    obtain ⟨f,hf⟩ : ∃ f : C, s f = t := Set.rangeFactorization_surjective t
    let m (e : L) : {g : C // s g = t} :=
      ⟨⟨(f.val.1.trans e.1.val, f.val.2.trans e.2.val),by
          intro x y
          refine (f.property.1 x y).trans (Iff.trans ?_ (same e.1 _ _).symm)
          exact ⟨fun h => ((same e.2 _ _).mpr h.symm).symm,fun h => ((same e.2 _ _).mp h.symm).symm⟩,
        fun x z n hn h => e.1.property.2 _ _ n hn (f.property.2.1 x z n hn h),
        fun x z n hn h => e.2.property.2 _ _ n hn (f.property.2.2 x z n hn h)⟩,by
        rw [← hf]
        exact Subtype.ext (Prod.ext (funext fun x => e.1.property.1 _) (funext fun y => e.2.property.1 _))⟩
    symm
    apply Nat.card_congr (Equiv.ofBijective m _)
    constructor
    · intro u v e
      apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.ext
      · intro x
        obtain ⟨z,rfl⟩ := f.val.1.surjective x
        exact congrArg (fun g : {g : C // s g = t} => g.val.val.1 z) e
      · intro x
        obtain ⟨z,rfl⟩ := f.val.2.surjective x
        exact congrArg (fun g : {g : C // s g = t} => g.val.val.2 z) e
    · rintro ⟨g,hg⟩
      have sig : signature g = signature f := congrArg Subtype.val (hg.trans hf.symm)
      obtain ⟨u,hu⟩ := move (r := q) f.val.1 g.val.1 (congrArg Prod.fst sig) f.property.2.1 g.property.2.1
      obtain ⟨v,hv⟩ := move (r := p) f.val.2 g.val.2 (congrArg Prod.snd sig) f.property.2.2 g.property.2.2
      exact ⟨(u,v),Subtype.ext (Subtype.ext (Prod.ext hu hv))⟩
  rw [Finset.sum_congr rfl (fun t _ => fib t)]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
end GraphCount
#print axioms GraphCount.factor
