import PowerMaps.GradedMatch
namespace Single
open GraphCount PowerIncidence
open scoped Classical
variable {G H : Type} [Group G] [Group H] {p q : ℕ}

abbrev Pairs (G : Type) [Group G] (p q : ℕ) := Σ x : Axis G p, Neigh q x
def encode (p q : ℕ) (a : ∀ x : G, x^(p*q) = 1) (x : G) : Pairs G p q :=
  ⟨proj p q a x,⟨⟨x^p,by rw [← pow_mul,a]⟩,Commute.pow_pow (Commute.refl x) _ _⟩⟩

theorem encBij (cop : p.Coprime q) (a : ∀ x : G, x^(p*q) = 1) :
    Function.Bijective (encode p q a) := by
  constructor
  · intro x y h
    exact GraphCount.unique cop (congrArg (fun z : Pairs G p q => z.2.val.val) h)
      (congrArg (fun z : Pairs G p q => z.1.val) h)
  · rintro ⟨⟨x,hx⟩,⟨⟨y,hy⟩,h⟩⟩
    obtain ⟨z,rfl,rfl⟩ := (joint cop hx hy).mp h
    exact ⟨z,rfl⟩

def zero (q : ℕ) (x : Axis G p) : Neigh q x := ⟨⟨1,one_pow _⟩,Commute.one_right _⟩

variable [Finite G] [Finite H] [pr : Fact p.Prime] [qr : Fact q.Prime]

theorem liftAxis (cop : p.Coprime q) (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1)
    (hist : Hist G H p q) :
    ∃ e : G ≃ H, (∀ x, orderOf (e x) = orderOf x) ∧
      ∀ x (n : ℤ), (q : ℤ) ∣ n → e (x^n) = e x ^ n := by
  obtain ⟨f,hf,pow⟩ := axisMatch hist
  have card (x) : Nat.card (Neigh q x) = Nat.card (Neigh q (f x)) :=
    congrArg Prod.snd (hf x).symm
  let g (x) := (Finite.card_eq.mp (card x)).some
  let k (x) := (g x).trans (Equiv.swap (g x (zero q x)) (zero q (f x)))
  let u := Equiv.ofBijective _ (encBij cop a)
  let v := Equiv.ofBijective _ (encBij cop b)
  let e := u.trans ((Equiv.sigmaCongr f k).trans v.symm)
  have enc (x) : encode p q b (e x) = ⟨f (u x).1,k _ (u x).2⟩ :=
    v.apply_symm_apply _
  have first (x) : e x ^ q = (f (proj p q a x)).val :=
    congrArg (fun z : Pairs H p q => z.1.val) (enc x)
  have snd (x) : e x ^ p = 1 ↔ x^p = 1 := by
    have t : e x ^ p = (k _ (u x).2).val.val :=
      congrArg (fun z : Pairs H p q => z.2.val.val) (enc x)
    have z : k _ (zero q (u x).1) = zero q (f (u x).1) := Equiv.swap_apply_left _ _
    rw [t]
    exact ⟨fun h => congrArg (fun y => y.val.val) ((k _).injective
      ((show k _ (u x).2 = zero q (f (u x).1) from Subtype.ext (Subtype.ext h)).trans z.symm)),
      fun h => congrArg (fun y => y.val.val)
        ((congrArg (k _) (show (u x).2 = zero q (u x).1 from Subtype.ext (Subtype.ext h))).trans z)⟩
  have both {L : Type} [Group L] (x : L) (m : ℕ) :
      x^m = 1 ↔ orderOf (x^p) ∣ m ∧ orderOf (x^q) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,← pow_mul,← pow_mul,
        mul_comm p,mul_comm q,pow_mul,pow_mul]
    exact ⟨fun h => by simp [h],fun h => GraphCount.unique cop
      (h.1.trans (one_pow _).symm) (h.2.trans (one_pow _).symm)⟩
  refine ⟨e,fun x => ?_,fun x n hn => ?_⟩
  · have l : orderOf (e x^p) = orderOf (x^p) := by
      by_cases z : x^p = 1
      · rw [(snd x).mpr z,z,orderOf_one,orderOf_one]
      rw [orderOf_eq_prime (show (e x^p)^q = 1 by rw [← pow_mul,b]) (mt (snd x).mp z),
          orderOf_eq_prime (show (x^p)^q = 1 by rw [← pow_mul,a]) z]
    have r : orderOf (e x^q) = orderOf (x^q) := by
      rw [first]
      exact congrArg Prod.fst (hf (proj p q a x))
    have t (m : ℕ) : e x ^ m = 1 ↔ x ^ m = 1 := by rw [both (e x),both x,l,r]
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((t _).mpr (pow_orderOf_eq_one _)))
      (orderOf_dvd_of_pow_eq_one ((t _).mp (pow_orderOf_eq_one _)))
  · have swap {L : Type} [Group L] (z : L) (i : ℕ) : (z^n)^i = (z^i)^n := by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    apply GraphCount.unique cop
    · have kill {L : Type} [Group L] (z : L) (hz : z^(p*q) = 1) : (z^n)^p = 1 := by
        rw [swap]
        obtain ⟨j,rfl⟩ := hn
        rw [zpow_mul,zpow_natCast,← pow_mul,hz,one_zpow]
      rw [(snd _).mpr (kill x (a _)),kill _ (b _)]
    · rw [first,swap,first]
      exact pow _ _ n (swap x q)

theorem individual (cop : p.Coprime q) (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1)
    (left : Hist G H p q) (right : Hist G H q p) (n : ℤ) :
    ∃ e : G ≃ H, ∀ x, e (x^n) = e x ^ n := by
  obtain ⟨f,ord,h⟩ := liftAxis cop a b left
  by_cases nq : (q : ℤ) ∣ n
  · exact ⟨f,fun x => h x n nq⟩
  by_cases np : (p : ℤ) ∣ n
  · obtain ⟨g,_,k⟩ := liftAxis cop.symm (by simpa [mul_comm] using a)
      (by simpa [mul_comm] using b) right
    exact ⟨g,fun x => k x n np⟩
  have card (t : ℕ) : Nat.card {x : G // orderOf x = t} = Nat.card {y : H // orderOf y = t} :=
    Nat.card_congr (f.subtypeEquiv fun x => by rw [ord])
  obtain ⟨e,_,he⟩ := graded orderOf orderOf id id id (ordLayer G) (ordLayer H)
    (fun _ _ => rfl) (fun _ _ => rfl) card
  refine ⟨e,fun x => ?_⟩
  have co := (pr.out.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr np)).mul_left
    (qr.out.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nq))
  have unit : IsUnit (n : ZMod (orderOf x)) := by
    have k := (ZMod.isUnit_iff_coprime _ _).mpr
      (co.symm.of_dvd_right (orderOf_dvd_of_pow_eq_one (a x)))
    cases n with
    | ofNat m => simpa using k
    | negSucc m => simpa [add_comm] using k.neg
  exact he x (x^n) n unit (powOrder x n unit) rfl
end Single
#print axioms Single.individual
