import PowerMaps.FreeCount
import PowerMaps.ClassProduct
namespace GraphCount
open OrbitCounts
variable {H : Type} [Group H] {p q : ℕ} [pr : Fact p.Prime]

def unitsFor (p : ℕ) (S : Set ℤ) := Subgroup.closure {u : (ZMod p)ˣ | ∃ n ∈ S, (n : ZMod p) = u.val}

private theorem order (l : Labels H p q) (h : ¬l.val.1) (x : Block l) :
    orderOf x.val.val = p := by
  apply orderOf_eq_prime x.val.property
  have e : (x.val.val = 1) = l.val.1 := congrArg (fun k : Labels H p q => k.val.1) x.property
  exact fun eq => h (Eq.mp e eq)

def act (l : Labels H p q) (u : (ZMod p)ˣ) (x : Block l) : Block l := by
  let n := u.val.cast (R := ℤ)
  let y : Axis H p := ⟨x.val.val^n,by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,x.val.property,one_zpow]⟩
  have hn : ¬(p : ℤ) ∣ n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,show (n : ZMod p) = u.val from ZMod.intCast_zmod_cast _]
    exact u.ne_zero
  exact ⟨y,(invariant pr.out x.val y n hn rfl).trans x.property⟩

private theorem test (l : Labels H p q) (h : ¬l.val.1) (u : (ZMod p)ˣ)
    (x y : Block l) (n : ℤ) (hn : (n : ZMod p) = u.val) :
    y = act l u x ↔ y.val.val = x.val.val ^ n := by
  have e : (act l u x).val.val = x.val.val ^ n := by
    change x.val.val ^ (u.val.cast : ℤ) = _
    rw [zpow_eq_zpow_iff_modEq,order l h,← ZMod.intCast_eq_intCast_iff,ZMod.intCast_zmod_cast,hn]
  rw [← e]
  exact ⟨fun a => by rw [a],fun a => Subtype.ext (Subtype.ext a)⟩

@[instance_reducible] private def action (l : Labels H p q) (h : ¬l.val.1) : MulAction (ZMod p)ˣ (Block l) where
  smul := act l
  one_smul x := ((test l h 1 x x 1 (by simp)).mpr (by simp)).symm
  mul_smul u v x := by
    symm
    apply (test l h (u*v) x _ ((v.val.cast : ℤ)*u.val.cast) (by
      rw [Int.cast_mul,ZMod.intCast_zmod_cast,ZMod.intCast_zmod_cast,mul_comm]; rfl)).mpr
    exact (zpow_mul x.val.val (v.val.cast : ℤ) u.val.cast).symm

theorem localCount [Finite H] (S : Set ℤ) (l : Labels H p q) (h : ¬l.val.1) :
    Nat.card (LocalMaps S l) = J (Nat.card (unitsFor p S)) (Nat.card (Block l)) := by
  let _ := action l h
  have free (x : Block l) : Function.Injective fun u : unitsFor p S => u • x := by
    intro u v eq
    have e : x.val.val ^ (u.val.val.cast : ℤ) = x.val.val ^ (v.val.val.cast : ℤ) :=
      congrArg (fun y : Block l => y.val.val) eq
    rw [zpow_eq_zpow_iff_modEq,order l h,← ZMod.intCast_eq_intCast_iff,
      ZMod.intCast_zmod_cast,ZMod.intCast_zmod_cast] at e
    exact Subtype.ext (Units.ext e)
  rw [← freeCount free]
  apply Nat.card_congr
  refine (Equiv.refl (Equiv.Perm (Block l))).subtypeEquiv ?_
  intro f
  constructor
  · intro hf u x
    have aux (v : (ZMod p)ˣ) (hv : v ∈ unitsFor p S) : ∀ y, f (v • y) = v • f y := by
      induction hv using Subgroup.closure_induction with
      | mem v hv =>
        obtain ⟨n,hn,eq⟩ := hv
        intro y
        exact (test l h v (f y) _ n eq).mpr
          (hf y (act l v y) n hn ((test l h v y _ n eq).mp rfl))
      | one => simp
      | mul a b _ _ ia ib => intro y; rw [mul_smul,ia,ib,mul_smul]
      | inv a _ ia =>
        intro y
        have e := ia (a⁻¹ • y)
        rw [smul_inv_smul] at e
        rw [e,inv_smul_smul]
    exact aux u.val u.property x
  · intro hf x z n hn hz
    by_cases e : (n : ZMod p) = 0
    · obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp e
      rw [zpow_mul,zpow_natCast,x.val.property,one_zpow] at hz
      exact (h ((show (z.val.val = 1) = l.val.1 from congrArg
        (fun k : Labels H p q => k.val.1) z.property) ▸ hz)).elim
    let u := Units.mk0 (n : ZMod p) e
    have mem : u ∈ unitsFor p S := Subgroup.subset_closure ⟨n,hn,rfl⟩
    have eq := (test l h u x z n rfl).mpr hz
    apply (test l h u (f x) (f z) n rfl).mp
    rw [eq]
    exact hf ⟨u,mem⟩ x
end GraphCount
#print axioms GraphCount.localCount

namespace GraphCount
variable {p q : ℕ} [Fact p.Prime]
theorem allUnits (p : ℕ) [Fact p.Prime] : Nat.card (unitsFor p Set.univ) = p-1 := by
  have top : unitsFor p Set.univ = ⊤ := by
    apply top_unique
    intro u _
    exact Subgroup.subset_closure ⟨u.val.cast,Set.mem_univ _,ZMod.intCast_zmod_cast _⟩
  rw [top,Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,ZMod.card_units]

theorem pairUnits (u : (ZMod p)ˣ) (hu : (q : ZMod p) = u.val) :
    Nat.card (unitsFor p {(p : ℤ),(q : ℤ)}) = orderOf u := by
  have e : {v : (ZMod p)ˣ | ∃ n ∈ ({(p : ℤ),(q : ℤ)} : Set ℤ), (n : ZMod p) = v.val} = {u} := by
    ext v
    constructor
    · rintro ⟨n,hn,eq⟩
      rcases hn with h|h
      · change n = p at h
        rw [h,Int.cast_natCast,ZMod.natCast_self] at eq
        exact (v.ne_zero eq.symm).elim
      · change n = q at h
        rw [h,Int.cast_natCast,hu] at eq
        exact Units.ext eq.symm
    · rintro (rfl : v = u)
      exact ⟨q,by simp,by rw [Int.cast_natCast,hu]⟩
  unfold unitsFor
  rw [e,← Subgroup.zpowers_eq_closure,Nat.card_zpowers]
end GraphCount
#print axioms GraphCount.pairUnits
#print axioms GraphCount.allUnits

namespace GraphCount
open scoped Classical
open OrbitCounts
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
  {p q : ℕ} [pr : Fact p.Prime] [qr : Fact q.Prime] {S : Set ℤ}

noncomputable def weight (H : Type) [Group H] (p q d : ℕ) [Fintype (Labels H p q)] :=
  ∏ l : Labels H p q, if l.val.1 then 1 else J d (Nat.card (Block l))

omit qr in
theorem weights [Fintype (Labels H p q)] :
    Nat.card (Internal H p q S) = weight H p q (Nat.card (unitsFor p S)) := by
  rw [product pr.out]
  apply Finset.prod_congr rfl
  intro l _
  split
  · rename_i h
    have one (x : Block l) : x.val.val = 1 :=
      Eq.mpr (congrArg (fun k : Labels H p q => k.val.1) x.property) h
    have : Subsingleton (Block l) :=
      ⟨fun x y => Subtype.ext (Subtype.ext ((one x).trans (one y).symm))⟩
    have : Nonempty (LocalMaps S l) := ⟨⟨Equiv.refl _,fun _ _ _ _ e => e⟩⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  · exact localCount S l (by assumption)

theorem witnesses [Fintype (Labels H p q)] [Fintype (Labels H q p)]
    (cop : p.Coprime q) (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)
    (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1) :
    Nat.card (Full G H S) = classes G H p q S *
      (weight H p q (Nat.card (unitsFor p S)) * weight H q p (Nat.card (unitsFor q S))) := by
  rw [factor cop hp hq a b,weights,weights]
end GraphCount
#print axioms GraphCount.witnesses
