import PowerMaps.Splitting
namespace KernelIso
open Primary Reconstruction
open scoped Classical
variable {A B I : Type} [CommGroup A] [CommGroup B]
  (φ : B →* MulAut A) (f : I → B) (K : Subgroup A)
def satisfies (l : List I) (n : ℕ) (x : K) :=
  x^n = 1 ∧ ∀ i ∈ l, φ (f i) x.val = x.val
noncomputable def tests (l : List I) (n : ℕ) := Nat.card {x : K // satisfies φ f K l n x}

theorem empty (n : ℕ) : tests φ f K [] n = mass K n := by
  unfold tests mass
  simp [satisfies]

theorem extra (l : List I) (i : I) (n : ℕ) :
    tests φ f (plus φ K (f i)) l n = tests φ f K (i::l) n := by
  apply Nat.card_congr
  let e : {x : plus φ K (f i) // satisfies φ f _ l n x} → {x : K // satisfies φ f _ (i::l) n x} :=
    fun x => ⟨⟨x.val.val,x.val.property.1⟩,Subtype.ext (congrArg (fun z : plus φ K (f i) => z.val) x.property.1),
      List.forall_mem_cons.mpr ⟨((sign φ K _ _).mp x.val.property).2,x.property.2⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  · intro y
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp y.property.2
    exact ⟨⟨⟨y.val.val,(sign φ K _ _).mpr ⟨y.val.property,a⟩⟩,
      Subtype.ext (congrArg (fun z : K => z.val) y.property.1),b⟩,rfl⟩

variable [Fintype A] [Fintype B] (cop : (Fintype.card A).Coprime (Fintype.card B))
include cop in
theorem factor (st : Stable φ K) (l : List I) (n : ℕ) (b : B) :
    tests φ f K l n = tests φ f (plus φ K b) l n * tests φ f (minus φ K b) l n := by
  unfold tests
  rw [← Nat.card_prod]
  let u := splitIso φ K st cop b
  have eq (x : plus φ K b × minus φ K b) :
      satisfies φ f K l n (u x) ↔ satisfies φ f _ l n x.1 ∧ satisfies φ f _ l n x.2 := by
    unfold satisfies
    rw [← map_pow,map_eq_one_iff u u.injective,Prod.ext_iff]
    simp only [Prod.fst_one,Prod.snd_one,u,fixedIf,forall_and]
    tauto
  symm
  let mk (x : {x : plus φ K b // satisfies φ f _ l n x} ×
      {x : minus φ K b // satisfies φ f _ l n x}) : {x : K // satisfies φ f K l n x} :=
    ⟨u (x.1.val,x.2.val),(eq _).mpr ⟨x.1.property,x.2.property⟩⟩
  apply Nat.card_congr (Equiv.ofBijective mk _)
  constructor
  · intro x y h
    have a : (x.1.val,x.2.val) = (y.1.val,y.2.val) := u.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst a)) (Subtype.ext (congrArg Prod.snd a))
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := u.surjective x
    obtain ⟨h,k⟩ := (eq z).mp hx
    exact ⟨(⟨z.1,h⟩,⟨z.2,k⟩),rfl⟩

omit [Fintype B] in
theorem pos (l : List I) (n : ℕ) : 0 < tests φ f K l n := by
  have : Nonempty {x : K // satisfies φ f K l n x} := ⟨⟨1,one_pow _,fun i _ => map_one _⟩⟩
  exact Nat.card_pos

variable {A' B' : Type} [CommGroup A'] [CommGroup B'] [Fintype A'] [Fintype B']
  (ψ : B' →* MulAut A') (g : I → B') (L : Subgroup A')
  (cop' : (Fintype.card A').Coprime (Fintype.card B'))
include cop cop' in
theorem matchPieces {m : ℕ} (hm : m ≠ 0) (da : Nat.card A ∣ m) (db : Nat.card A' ∣ m)
    (st : Stable φ K) (st' : Stable ψ L) (l : List I)
    (same : ∀ s : List I, ∀ k : ℕ, tests φ f K s (rad m ^ k) = tests ψ g L s (rad m ^ k)) :
    ∃ γ : K ≃* L, ∀ i ∈ l, ∀ x : K, φ (f i) x.val = x.val ↔ ψ (g i) (γ x).val = (γ x).val := by
  induction l generalizing K L with
  | nil =>
    obtain ⟨e⟩ := iso hm (K.card_subgroup_dvd_card.trans da) (L.card_subgroup_dvd_card.trans db)
      (fun k => by rw [← empty φ f,← empty ψ g]; exact same [] k)
    exact ⟨e,by simp⟩
  | cons i l ih =>
    have both (s : List I) (k : ℕ) :
        tests φ f (plus φ K (f i)) s (rad m ^ k) = tests ψ g (plus ψ L (g i)) s (rad m ^ k) := by
      rw [extra,extra,same]
    have rest (s : List I) (k : ℕ) :
        tests φ f (minus φ K (f i)) s (rad m ^ k) = tests ψ g (minus ψ L (g i)) s (rad m ^ k) := by
      have e := same s k
      rw [factor φ f K cop st s _ (f i),factor ψ g L cop' st' s _ (g i),both] at e
      exact Nat.eq_of_mul_eq_mul_left (pos _ _ _ _ _) e
    obtain ⟨a,ha⟩ := ih _ _ (plusStable φ K st _) (plusStable ψ L st' _) both
    obtain ⟨b,hb⟩ := ih _ _ (minusStable φ K st _) (minusStable ψ L st' _) rest
    let u := splitIso φ K st cop (f i)
    let v := splitIso ψ L st' cop' (g i)
    refine ⟨(u.symm.trans (a.prodCongr b)).trans v,?_⟩
    intro j hj x
    obtain ⟨z,rfl⟩ := u.surjective x
    simp only [MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
    rw [fixedIf,fixedIf,show a.prodCongr b z = (a z.1,b z.2) from rfl]
    rcases List.mem_cons.mp hj with rfl|hj
    · have left := ((sign φ K _ _).mp z.1.property).2
      have right := ((sign ψ L _ _).mp (a z.1).property).2
      refine and_congr (iff_of_true left right) ⟨fun h => ?_,fun h => ?_⟩
      · have h1 : z.2 = 1 := Subtype.ext (trivialPart φ K cop _ _ z.2.property h)
        rw [h1,map_one]; exact map_one _
      · have h1 : b z.2 = 1 := Subtype.ext (trivialPart ψ L cop' _ _ (b z.2).property h)
        rw [(map_eq_one_iff b b.injective).mp h1]; exact map_one _
    · exact and_congr (ha j hj _) (hb j hj _)

include cop cop' in
theorem gamma (size : Fintype.card A = Fintype.card A') (α : A ≃ A') (β : B ≃ B')
    (one : α 1 = 1)
    (power : ∀ x, α (x ^ rad (Fintype.card A)) = α x ^ rad (Fintype.card A))
    (colors : ∀ b x, φ b x = x ↔ ψ (β b) (α x) = α x) :
    ∃ γ : A ≃* A', ∀ b x, φ b x = x ↔ ψ (β b) (γ x) = γ x := by
  let m := Fintype.card A
  let e : (⊤ : Subgroup A) ≃ (⊤ : Subgroup A') :=
    (Subgroup.topEquiv.toEquiv.trans α).trans Subgroup.topEquiv.symm.toEquiv
  have same (s : List B) (k : ℕ) :
      tests φ id ⊤ s (rad m ^ k) = tests ψ β ⊤ s (rad m ^ k) := by
    unfold tests
    apply Nat.card_congr
    apply e.subtypeEquiv
    intro x
    have t : x ^ (rad m ^ k) = 1 ↔ e x ^ (rad m ^ k) = 1 := by
      rw [← Subtype.coe_inj,← Subtype.coe_inj (a := e x ^ (rad m ^ k))]
      change x.val ^ (rad m ^ k) = 1 ↔ α x.val ^ (rad m ^ k) = 1
      rw [← Primary.iterate α power k,← one,α.injective.eq_iff]
    exact and_congr t (forall_congr' fun i => forall_congr' fun _ => colors i x.val)
  have da : Nat.card A ∣ m := by rw [Nat.card_eq_fintype_card]
  have db : Nat.card A' ∣ m := by rw [Nat.card_eq_fintype_card,← size]
  obtain ⟨g,h⟩ := matchPieces φ id ⊤ cop ψ β ⊤ cop' Fintype.card_ne_zero da db
    (fun _ _ _ => Subgroup.mem_top _) (fun _ _ _ => Subgroup.mem_top _) Finset.univ.toList same
  exact ⟨(Subgroup.topEquiv.symm.trans g).trans Subgroup.topEquiv,fun b x =>
    h b (by simp) (Subgroup.topEquiv.symm x)⟩

open SemidirectProduct
include cop cop' in
theorem assemble (α : A ≃ A') (β : B ≃ B')
    (one : α 1 = 1)
    (power : ∀ x, α (x ^ rad (Fintype.card A)) = α x ^ rad (Fintype.card A))
    (powersB : ∀ b (t : ℤ), β (b^t) = β b ^ t)
    (colors : ∀ b x, φ b x = x ↔ ψ (β b) (α x) = α x) :
    ∃ f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'), ∀ x (t : ℤ), f (x^t) = (f x)^t := by
  obtain ⟨γ,h⟩ := gamma φ cop ψ cop' (Fintype.card_congr α) α β one power colors
  exact reconstruct φ ψ cop γ β h cop' powersB
end KernelIso
#print axioms KernelIso.gamma
#print axioms KernelIso.assemble
