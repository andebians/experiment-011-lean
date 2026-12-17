import PowerMaps.PowerIncidence
namespace GraphCount
open PowerIncidence
variable {G H : Type} [Group G] [Group H] {p q : ℕ}

abbrev Axis (G : Type) [Group G] (p : ℕ) := {x : G // x^p = 1}
def proj (p q : ℕ) (e : ∀ x : G, x^(p*q) = 1) (x : G) : Axis G p :=
  ⟨x^q,by rw [← pow_mul,mul_comm,e]⟩

theorem unique (cop : p.Coprime q) {x y : G} (a : x^p = y^p) (b : x^q = y^q) : x = y := by
  obtain ⟨u,v,h⟩ := cop.isCoprime
  have split (z : G) : (z^p)^u * (z^q)^v = z := by
    rw [← zpow_natCast,← zpow_natCast z q,← zpow_mul,← zpow_mul,← zpow_add,
      mul_comm _ u,mul_comm _ v,h,zpow_one]
  exact (split x).symm.trans (by rw [a,b,split])

abbrev Full (G H : Type) [Group G] [Group H] (S : Set ℤ) :=
  {f : G ≃ H // ∀ x, ∀ n ∈ S, f (x^n) = f x ^ n}
abbrev Sides (G H : Type) [Group G] [Group H] (p q : ℕ) (S : Set ℤ) :=
  {l : (Axis G p ≃ Axis H p) × (Axis G q ≃ Axis H q) //
    (∀ x y, Commute x.val y.val ↔ Commute (l.1 x).val (l.2 y).val) ∧
    (∀ x z, ∀ n ∈ S, z.val = x.val ^ n → (l.1 z).val = (l.1 x).val ^ n) ∧
    (∀ x z, ∀ n ∈ S, z.val = x.val ^ n → (l.2 z).val = (l.2 x).val ^ n)}

variable {S : Set ℤ} (cop : p.Coprime q) (hp : (p : ℤ) ∈ S) (hq : (q : ℤ) ∈ S)
  (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1)
include cop hp hq a b in
theorem count : Nat.card (Full G H S) = Nat.card (Sides G H p q S) := by
  classical
  have restrict (f : Full G H S) : ∃ l : Sides G H p q S,
      (∀ x, (l.val.1 x).val = f.val x.val) ∧ (∀ x, (l.val.2 x).val = f.val x.val) := by
    have nat (n : ℕ) (hn : (n : ℤ) ∈ S) (x : G) : f.val (x^n) = f.val x ^ n := by
      simpa using f.property x n hn
    have one := fixes (⟨f.val,nat p hp,nat q hq⟩ : Witness G H p q) b
    change f.val 1 = 1 at one
    let axis (n : ℕ) (hn : (n : ℤ) ∈ S) : Axis G n ≃ Axis H n :=
      f.val.subtypeEquiv fun x => by rw [← nat n hn,← one,f.val.injective.eq_iff]
    refine ⟨⟨(axis p hp,axis q hq),?_,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
    · intro x y
      rw [joint cop x.property y.property,joint cop (axis p hp x).property (axis q hq y).property]
      change _ ↔ ∃ z : H, z^q = f.val x.val ∧ z^p = f.val y.val
      constructor
      · rintro ⟨z,h,k⟩
        exact ⟨f.val z,(nat q hq z).symm.trans (congrArg f.val h),(nat p hp z).symm.trans (congrArg f.val k)⟩
      · rintro ⟨z,h,k⟩
        obtain ⟨t,rfl⟩ := f.val.surjective z
        exact ⟨t,f.val.injective ((nat q hq t).trans h),f.val.injective ((nat p hp t).trans k)⟩
    · exact fun x z n hn e => (congrArg f.val e).trans (f.property x.val n hn)
    · exact fun x z n hn e => (congrArg f.val e).trans (f.property x.val n hn)
  choose r left right using restrict
  have pa (f : Full G H S) (x : G) : f.val x ^ q = ((r f).val.1 (proj p q a x)).val := by
    rw [left]; simpa [proj] using (f.property x q hq).symm
  have a' : ∀ x : G, x^(q*p) = 1 := by simpa [mul_comm q p] using a
  have pb (f : Full G H S) (x : G) : f.val x ^ p = ((r f).val.2 (proj q p a' x)).val := by
    rw [right]; simpa [proj] using (f.property x p hp).symm
  apply Nat.card_congr (Equiv.ofBijective r _)
  constructor
  · intro f g e
    apply Subtype.ext
    exact Equiv.ext fun x => unique cop (by rw [pb,pb,e]) (by rw [pa,pa,e])
  intro l
  let X := proj p q a
  let Y := proj q p a'
  have lift (x : G) : ∃ z : H, z^q = (l.val.1 (X x)).val ∧ z^p = (l.val.2 (Y x)).val :=
    (joint cop (l.val.1 (X x)).property (l.val.2 (Y x)).property).mp
      ((l.property.1 _ _).mp ((Commute.refl x).pow_pow q p))
  choose f fx fy using lift
  have inj : Function.Injective f := by
    intro x y e
    have h : Y x = Y y := l.val.2.injective (Subtype.ext (by rw [← fy,← fy,e]))
    have k : X x = X y := l.val.1.injective (Subtype.ext (by rw [← fx,← fx,e]))
    exact unique cop (congrArg Subtype.val h) (congrArg Subtype.val k)
  have sur : Function.Surjective f := by
    intro z
    have b' : ∀ x : H, x^(q*p) = 1 := by simpa [mul_comm q p] using b
    obtain ⟨u,hu⟩ := l.val.1.surjective (proj p q b z)
    obtain ⟨v,hv⟩ := l.val.2.surjective (proj q p b' z)
    have comm := (l.property.1 u v).mpr (by rw [hu,hv]; exact (Commute.refl z).pow_pow q p)
    obtain ⟨x,h,k⟩ := (joint cop u.property v.property).mp comm
    have ex : X x = u := Subtype.ext h
    have ey : Y x = v := Subtype.ext k
    exact ⟨x,unique cop (by rw [fy,ey,hv]; rfl) (by rw [fx,ex,hu]; rfl)⟩
  have swap {T : Type} [Group T] (x : T) (n : ℤ) (k : ℕ) : (x^n)^k = (x^k)^n := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  have ok (x : G) (n : ℤ) (hn : n ∈ S) : f (x^n) = f x ^ n := by
    apply unique cop
    · rw [fy,swap (f x),fy]
      exact l.property.2.2 _ _ n hn (swap x n p)
    · rw [fx,swap (f x),fx]
      exact l.property.2.1 _ _ n hn (swap x n q)
  let F : Full G H S := ⟨Equiv.ofBijective f ⟨inj,sur⟩,ok⟩
  refine ⟨F,Subtype.ext (Prod.ext (Equiv.ext fun x => Subtype.ext ?_) (Equiv.ext fun y => Subtype.ext ?_))⟩
  · rw [left]
    change f x.val = _
    apply unique cop
    · have pow := ok x.val p hp
      simp only [zpow_natCast,x.property] at pow
      rw [← pow,(l.val.1 x).property]
      exact fixes (⟨F.val,fun t => by simpa using F.property t p hp,fun t => by simpa using F.property t q hq⟩ : Witness G H p q) b
    · rw [fx]; simpa using l.property.2.1 x (X x.val) q hq (by simp [X,proj])
  · rw [right]
    change f y.val = _
    apply unique cop
    · rw [fy]; simpa using l.property.2.2 y (Y y.val) p hp (by simp [Y,proj])
    · have pow := ok y.val q hq
      simp only [zpow_natCast,y.property] at pow
      rw [← pow,(l.val.2 y).property]
      exact fixes (⟨F.val,fun t => by simpa using F.property t p hp,fun t => by simpa using F.property t q hq⟩ : Witness G H p q) b
end GraphCount
#print axioms GraphCount.count
