import Mathlib

namespace PowerIncidence
variable {G H : Type} [Group G] [Group H] {p q : ℕ}

private theorem inversePower (cop : p.Coprime q) {x : G} (hx : x^p = 1) :
    ∃ a : ℤ, (x^a)^q = x := by
  obtain ⟨u,v,h⟩ := cop.isCoprime
  refine ⟨v, ?_⟩
  have eq := congrArg (fun t : ℤ => x^t) h
  change x^(u * (p : ℤ) + v * (q : ℤ)) = x^(1 : ℤ) at eq
  rw [zpow_add, mul_comm u, zpow_mul, zpow_natCast, hx, one_zpow, one_mul,
      zpow_mul, zpow_natCast, zpow_one] at eq
  exact eq

theorem joint (cop : p.Coprime q) {x y : G} (hx : x^p = 1) (hy : y^q = 1) :
    Commute x y ↔ ∃ z : G, z^q = x ∧ z^p = y := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := inversePower cop hx
    obtain ⟨b,hb⟩ := inversePower cop.symm hy
    have t := h.zpow_zpow a b
    refine ⟨x^a * y^b, ?_, ?_⟩
    · rw [t.mul_pow, ha, ← zpow_natCast (y^b), ← zpow_mul, mul_comm b,
        zpow_mul, zpow_natCast, hy, one_zpow, mul_one]
    · rw [t.mul_pow, hb, ← zpow_natCast (x^a), ← zpow_mul, mul_comm a,
        zpow_mul, zpow_natCast, hx, one_zpow, one_mul]
  · rintro ⟨z,rfl,rfl⟩
    exact (Commute.refl z).pow_pow q p

abbrev Side (G : Type) [Group G] (p : ℕ) := {x : G // x^p = 1 ∧ x ≠ 1}

structure Witness (G H : Type) [Group G] [Group H] (p q : ℕ) where
  f : G ≃ H
  left : ∀ x, f (x^p) = f x ^ p
  right : ∀ x, f (x^q) = f x ^ q

variable (w : Witness G H p q) (expH : ∀ y : H, y^(p*q) = 1)
include w expH in
theorem fixes : w.f 1 = 1 := by
  have h := expH (w.f 1)
  rw [pow_mul, ← w.left, one_pow, ← w.right, one_pow] at h
  exact h

def onSide (f : G ≃ H) (h : f 1 = 1) {r : ℕ} (hr : ∀ x, f (x^r) = f x ^ r) :
    Side G r ≃ Side H r :=
  f.subtypeEquiv fun x => by rw [← hr, ← h, f.injective.eq_iff, f.injective.ne_iff]

include w expH in
theorem graph (cop : p.Coprime q) :
    ∃ (l : Side G p ≃ Side H p) (r : Side G q ≃ Side H q),
      ∀ x y, Commute x.val y.val ↔ Commute (l x).val (r y).val := by
  refine ⟨onSide w.f (fixes w expH) w.left, onSide w.f (fixes w expH) w.right, ?_⟩
  intro x y
  change Commute x.val y.val ↔ Commute (w.f x.val) (w.f y.val)
  rw [joint cop x.property.1 y.property.1, joint cop (show (w.f x.val)^p = 1 by
    rw [← w.left, x.property.1, fixes w expH]) (show (w.f y.val)^q = 1 by
    rw [← w.right, y.property.1, fixes w expH])]
  constructor
  · rintro ⟨z,hz,hz'⟩
    exact ⟨w.f z, (w.right z).symm.trans (congrArg w.f hz),
      (w.left z).symm.trans (congrArg w.f hz')⟩
  · rintro ⟨t,ht,ht'⟩
    obtain ⟨z,rfl⟩ := w.f.surjective t
    exact ⟨z,w.f.injective ((w.right z).trans ht),w.f.injective ((w.left z).trans ht')⟩
end PowerIncidence
#print axioms PowerIncidence.graph

namespace PowerIncidence
variable {L R C L' R' C' : Type}
-- Each left neighbourhood lies below some column neighbourhood.
-- Distinct columns can be separated in each direction by right vertices.
structure Columns (adj : L → R → Prop) (inc : C → R → Prop) : Prop where
  single : ∀ c, ∃ x, ∀ y, adj x y ↔ inc c y
  cover : ∀ x, ∃ c, ∀ y, adj x y → inc c y
  separate : ∀ c d, (∀ y, inc c y → inc d y) → c = d

variable {a : L → R → Prop} {b : L' → R' → Prop}
  {i : C → R → Prop} {j : C' → R' → Prop}

theorem transport (A : Columns a i) (B : Columns b j)
    (l : L ≃ L') (r : R ≃ R') (edge : ∀ x y, a x y ↔ b (l x) (r y)) (c : C) :
    ∃ d, ∀ y, i c y ↔ j d (r y) := by
  obtain ⟨x,hx⟩ := A.single c
  obtain ⟨d,hd⟩ := B.cover (l x)
  obtain ⟨z,hz⟩ := B.single d
  obtain ⟨t,rfl⟩ := l.surjective z
  obtain ⟨e,he⟩ := A.cover t
  have fwd (y) (h : i c y) : j d (r y) :=
    hd _ ((edge x y).mp ((hx y).mpr h))
  have back (y) (h : j d (r y)) : i e y :=
    he _ ((edge t y).mpr ((hz _).mpr h))
  have eq := A.separate c e fun y h => back y (fwd y h)
  subst e
  exact ⟨d,fun y => ⟨fwd y,back y⟩⟩

theorem incidence (A : Columns a i) (B : Columns b j)
    (l : L ≃ L') (r : R ≃ R') (edge : ∀ x y, a x y ↔ b (l x) (r y)) :
    ∃ f : C ≃ C', ∀ c y, i c y ↔ j (f c) (r y) := by
  choose f hf using transport A B l r edge
  have inj : Function.Injective f := by
    intro c d eq
    apply A.separate
    intro y h
    exact (hf d y).mpr (eq ▸ (hf c y).mp h)
  have sur : Function.Surjective f := by
    intro d
    obtain ⟨c,hc⟩ := transport B A l.symm r.symm
      (fun x y => by simpa using (edge (l.symm x) (r.symm y)).symm) d
    refine ⟨c,B.separate _ _ ?_⟩
    intro z hz
    obtain ⟨y,rfl⟩ := r.surjective z
    apply (hc _).mpr
    simpa using (hf c y).mpr hz
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩
end PowerIncidence
#print axioms PowerIncidence.incidence
