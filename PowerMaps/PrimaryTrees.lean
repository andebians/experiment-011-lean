import PowerMaps.Bounded
namespace TreeTests

private theorem byFibres {A B Z : Type} [DecidableEq B] (F : Finset A)
    (g : A → B) (f : A → Z) (m b : ℕ) (hm : 0 < m) (limit : F.card ≤ b)
    (uniform : ∀ a ∈ F, (F.filter fun z => g z = g a).card = m)
    (constant : ∀ a z, g z = g a → f z = f a) :
    Compressed m (b/m) (F.val.map f) := by
  classical
  let L := F.image g
  have pick (u : B) (hu : u ∈ L) : ∃ z, z ∈ F ∧ g z = u := Finset.mem_image.mp hu
  by_cases h : Nonempty A
  · choose! r hr using pick
    let t (u : B) := f (r u)
    have eq : F.val.map f = m • L.val.map t := by
      have one (s : Finset A) : ∑ a ∈ s, ({f a} : Multiset Z) = s.val.map f := by
        simpa only [Finset.sum_eq_multiset_sum,Multiset.map_map,Function.comp_def] using
          Multiset.sum_map_singleton (s.val.map f)
      rw [← one,← Finset.sum_fiberwise_of_maps_to (s := F) (t := L) (g := g)
        (fun a ha => Finset.mem_image_of_mem g ha)]
      have rhs : ∑ u ∈ L, ({t u} : Multiset Z) = L.val.map t := by
        simpa only [Finset.sum_eq_multiset_sum,Multiset.map_map,Function.comp_def] using
          Multiset.sum_map_singleton (L.val.map t)
      rw [← rhs,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨ha,he⟩ := hr u hu
      have count := uniform _ ha
      rw [he] at count
      rw [← count,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      rw [constant (r u) i ((Finset.mem_filter.mp hi).2.trans he.symm)]
    refine ⟨L.val.map t,?_,eq⟩
    rw [Nat.le_div_iff_mul_le hm,mul_comm,← Multiset.card_nsmul,← eq,Multiset.card_map]
    exact limit
  · have e : F = ∅ := Finset.eq_empty_of_forall_notMem fun a _ => h ⟨a⟩
    exact ⟨0,by simp,by simp [e]⟩

variable {G C : Type} [CommGroup G] [Fintype G] [DecidableEq G] [DecidableEq C]
  {p w : ℕ} [fact : Fact p.Prime]

def primary (col : G → C) (n : ℕ) : System G C :=
  ⟨col,fun x => Finset.univ.filter fun z => z^n = x⟩

omit [DecidableEq C] in
theorem memChild (col : G → C) (n : ℕ) (x z : G) :
    z ∈ (primary col n).child x ↔ z^n = x := by simp [primary]

private theorem fibreCard {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    (n : ℕ) (a : H) :
    (Finset.univ.filter fun z : H => z^n = a^n).card =
      Nat.card (powMonoidHom (α := H) n).ker := by
  let e : {z : H // z^n = a^n} ≃ (powMonoidHom (α := H) n).ker :=
    { toFun := fun z => ⟨z.val/a,by
        change (z.val/a)^n = 1
        rw [div_pow,z.property,div_eq_one]⟩
      invFun := fun z => ⟨z.val*a,by
        have k : z.val^n = 1 := z.property
        rw [mul_pow,k,one_mul]⟩
      left_inv := fun z => Subtype.ext (div_mul_cancel _ _)
      right_inv := fun z => Subtype.ext (mul_div_cancel_right _ _) }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]

omit [Fintype G] [DecidableEq G] in
private theorem gcdPow (P : IsPGroup p G) (hw : p.Coprime w) (a : G) (ha : a ≠ 1) :
    (orderOf a).gcd (p*w) = p := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp P a
  cases k with
  | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hk))).elim
  | succ k =>
    rw [hk,pow_succ',Nat.gcd_mul_left,(hw.pow_left k).gcd_eq_one,mul_one]

omit [DecidableEq G] in
private theorem equalOrder (P : IsPGroup p G) (hw : p.Coprime w)
    {a z : G} (ha : a ≠ 1) (hz : z ≠ 1) (he : z^(p*w) = a^(p*w)) :
    orderOf z = orderOf a := by
  have eq (t : G) (ht : t ≠ 1) : orderOf (t^(p*w)) * p = orderOf t := by
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf t) (p*w))
    rwa [← orderOf_pow,gcdPow P hw t ht] at e
  rw [← eq z hz,← eq a ha,he]

theorem profileEq (P : IsPGroup p G) (col : G → C)
    (colors : ∀ a z : G, Subgroup.zpowers z = Subgroup.zpowers a → col z = col a)
    (n : ℕ) (a z : G) (he : Subgroup.zpowers z = Subgroup.zpowers a) :
    count (primary col n) z = count (primary col n) a := by
  by_cases h : a = 1
  · have h' := Subgroup.zpowers_le.mp he.le
    rw [h,Subgroup.zpowers_one_eq_bot] at h'
    exact congrArg _ (show z = a from h'.trans h.symm)
  have az : z ∈ Subgroup.zpowers a := Subgroup.zpowers_le.mp he.le
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp az)
  subst z
  have ho : orderOf (a^k) = orderOf a := by rw [← Nat.card_zpowers,he,Nat.card_zpowers]
  have cp : p.Coprime k := by
    obtain ⟨u,hu⟩ := IsPGroup.iff_orderOf.mp P a
    have hp : p ∣ orderOf a := by
      cases u with
      | zero => exact (h (orderOf_eq_one_iff.mp (by simpa using hu))).elim
      | succ u => rw [hu,pow_succ]; exact dvd_mul_left _ _
    have hg := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf a) k)
    rw [← orderOf_pow,ho] at hg
    have e := Nat.eq_of_mul_eq_mul_left (orderOf_pos a) (hg.trans (mul_one _).symm)
    exact Nat.Coprime.of_dvd_left hp (Nat.coprime_iff_gcd_eq_one.mpr e)
  obtain ⟨l,hl⟩ := IsPGroup.iff_card.mp P
  have cg : (Nat.card G).Coprime k := by rw [hl]; exact cp.pow_left l
  let f := powCoprime (G := G) cg
  have sub (x : G) : Subgroup.zpowers (x^k) = Subgroup.zpowers x := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x k))
    rw [Nat.card_zpowers,Nat.card_zpowers,orderOf_pow,
      (cg.of_dvd_left (orderOf_dvd_natCard x)).gcd_eq_one,Nat.div_one]
  funext t
  generalize a = x
  induction t generalizing x with
  | unit => simp [count]
  | mark c => by_cases hxc : col x = c <;> simp [count,primary,colors _ _ (sub x),hxc]
  | join s t ih jh => rw [count,count,ih,jh]
  | branch t ih =>
    rw [count,count]
    symm
    let e := f.subtypeEquiv (p := fun y => y ∈ (primary col n).child x)
      (q := fun y => y ∈ (primary col n).child (x^k)) (fun y => by
        rw [memChild,memChild]
        change y^n = x ↔ (y^k)^n = x^k
        rw [← pow_mul,mul_comm,pow_mul]
        exact f.injective.eq_iff.symm)
    exact Fintype.sum_equiv e _ _ (fun i => (ih i.val).symm)

open scoped Classical
private theorem localSize (P : IsPGroup p G) (hw : p.Coprime w)
    (a : G) (ha : a ≠ 1) :
    (Finset.univ.filter fun z : G => z^(p*w) = a^(p*w) ∧
      Subgroup.zpowers z = Subgroup.zpowers a).card =
      if a^(p*w) = 1 then p-1 else p := by
  classical
  let H := Subgroup.zpowers a
  let u : H := ⟨a,Subgroup.mem_zpowers a⟩
  let F := Finset.univ.filter fun z : H => z^(p*w) = u^(p*w)
  have card : F.card = p := by
    unfold F
    rw [fibreCard,IsCyclic.card_powMonoidHom_ker]
    unfold H
    rw [Nat.card_zpowers,gcdPow P hw a ha]
  have cmp : (F.erase 1).card = (Finset.univ.filter fun z : G =>
      z^(p*w) = a^(p*w) ∧ Subgroup.zpowers z = Subgroup.zpowers a).card := by
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      obtain ⟨hn,hh⟩ := Finset.mem_erase.mp hz
      have he : z.val^(p*w) = a^(p*w) := congrArg Subtype.val (Finset.mem_filter.mp hh).2
      have hn' : z.val ≠ 1 := fun e => hn (Subtype.ext e)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property) ?_⟩
      rw [Nat.card_zpowers,Nat.card_zpowers,equalOrder P hw ha hn' he]
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro z hz
      obtain ⟨_,he,hg⟩ := Finset.mem_filter.mp hz
      refine ⟨⟨z,Subgroup.zpowers_le.mp hg.le⟩,Finset.mem_erase.mpr ⟨?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext he⟩⟩,rfl⟩
      intro e
      have ez : z = 1 := congrArg Subtype.val e
      have h := Subgroup.zpowers_le.mp hg.ge
      rw [ez,Subgroup.zpowers_one_eq_bot] at h
      exact ha h
  rw [← cmp]
  have inF : (1 : H) ∈ F ↔ a^(p*w) = 1 := by
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,one_pow]
    exact ⟨fun e => congrArg Subtype.val e.symm, fun e => Subtype.ext e.symm⟩
  split
  · rename_i h; rw [Finset.card_erase_of_mem (inF.mpr h),card]
  · rename_i h; rw [Finset.erase_eq_of_notMem (mt inF.mp h),card]

noncomputable def degree (G : Type) [CommGroup G] (p : ℕ) :=
  Nat.card (powMonoidHom (α := G) p).ker

omit [DecidableEq G] in
theorem kernelSize (P : IsPGroup p G) (hw : p.Coprime w) :
    degree G (p*w) = degree G p := by
  obtain ⟨k,h⟩ := IsPGroup.iff_card.mp P
  have cw : (Nat.card G).Coprime w := by rw [h]; exact hw.pow_left k
  have eq : (powMonoidHom (α := G) (p*w)).ker = (powMonoidHom (α := G) p).ker := by
    ext x
    change x^(p*w) = 1 ↔ x^p = 1
    rw [pow_mul]; conv_lhs => rhs; rw [← one_pow w]
    exact (powCoprime (G := G) cw).injective.eq_iff (a := x^p) (b := 1)
  unfold degree
  rw [eq]

theorem regularPrimary (P : IsPGroup p G) (hw : p.Coprime w)
    (col : G → C) (colors : ∀ a z : G, Subgroup.zpowers z = Subgroup.zpowers a → col z = col a)
    {D : ℕ} (high : degree G p ≤ D) :
    Regular (primary col (p*w)) 1 (D/p) ((D-1)/(p-1)) p (p-1) := by
  have hp := fact.out.one_lt
  let S := primary col (p*w)
  have fixed (k : ℕ) (a z : G) (h : Subgroup.zpowers z = Subgroup.zpowers a) :
      prof S k (D/p) (D/p) z = prof S k (D/p) (D/p) a := by
    funext t
    exact congrFun (profileEq P col colors (p*w) a z h) t.val
  have full (x : G) (a : G) (h : a ∈ S.child x) : (S.child x).card = degree G p := by
    have hx := (memChild col (p*w) x a).mp h
    rw [← hx,← kernelSize P hw]
    exact fibreCard (p*w) a
  constructor
  · intro k
    apply byFibres _ Subgroup.zpowers _ (p-1) (D-1) (by omega) _ _ (fixed k)
    · have h : (1 : G) ∈ S.child 1 := (memChild _ _ _ _).mpr (one_pow _)
      rw [Finset.card_erase_of_mem h,full _ _ h]
      omega
    · intro a ha
      obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
      have eq := (memChild _ _ _ _).mp ha
      have e := localSize P hw a hne
      simp only [eq,↓reduceIte] at e
      refine Eq.trans (congrArg Finset.card ?_) e
      ext z
      simp only [Finset.mem_filter,Finset.mem_erase,memChild,Finset.mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.1.2,h.2⟩
      · rintro ⟨h,hg⟩
        refine ⟨⟨?_,h⟩,hg⟩
        intro ez
        have m := Subgroup.zpowers_le.mp hg.ge
        rw [ez,Subgroup.zpowers_one_eq_bot] at m
        exact hne m
  · intro x hx k
    apply byFibres _ Subgroup.zpowers _ p D (by omega) _ _ (fixed k)
    · by_cases h : (S.child x).Nonempty
      · obtain ⟨a,h⟩ := h
        rw [full _ _ h]; exact high
      · change (S.child x).card ≤ D
        rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    · intro a ha
      have eq := (memChild _ _ _ _).mp ha
      have hn : a ≠ 1 := by intro he; rw [he,one_pow] at eq; exact hx eq.symm
      have e := localSize P hw a hn
      simp only [eq,hx,↓reduceIte] at e
      refine Eq.trans (congrArg Finset.card ?_) e
      ext z
      simp only [Finset.mem_filter,memChild,Finset.mem_univ,true_and]

omit [DecidableEq G] [Fintype G] fact in
theorem killed {N : ℕ} (h : ∀ x : G, x^(p^N) = 1) (x : G) :
    (fun y : G => y^(p*w))^[N] x = 1 := by
  have it (k : ℕ) : (fun y : G => y^(p*w))^[k] x = x^((p*w)^k) := by
    induction k with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ,← pow_mul]
  rw [it,mul_pow,pow_mul,h,one_pow]

variable {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]

theorem recoverPrimary (P : IsPGroup p G) (P' : IsPGroup p H) (hw : p.Coprime w)
    (col : G → C) (col' : H → C)
    (colors : ∀ a z : G, Subgroup.zpowers z = Subgroup.zpowers a → col z = col a)
    (colors' : ∀ a z : H, Subgroup.zpowers z = Subgroup.zpowers a → col' z = col' a)
    {D N : ℕ} (high : degree G p ≤ D) (high' : degree H p ≤ D)
    (kill : ∀ x : G, x^(p^(N+1)) = 1) (kill' : ∀ x : H, x^(p^(N+1)) = 1)
    (size : Fintype.card G = Fintype.card H)
    (tests : ∀ t, allowed (D/p) (N+1) ((D-1)/(p-1)) t →
      count (primary col (p*w)) 1 t = count (primary col' (p*w)) 1 t) :
    ∃ f : G ≃ H, f 1 = 1 ∧ (∀ x, f (x^(p*w)) = f x ^ (p*w)) ∧
      ∀ x, col x = col' (f x) := by
  have hp := fact.out.one_lt
  have bw : D/p ≤ (D-1)/(p-1) := by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_sub,Nat.mul_one]
    have h := Nat.div_mul_le_self D p
    by_cases hz : D/p = 0
    · simp [hz]
    · exact (Nat.sub_le_sub_right h _).trans (Nat.sub_le_sub_left (Nat.one_le_iff_ne_zero.mpr hz) _)
  exact bounded _ _ (fun x => x^(p*w)) (fun x => x^(p*w)) (memChild col _) (memChild col' _)
    1 1 (one_pow _) (one_pow _) N (killed kill) (killed kill') size bw
    (by omega : 0 < p) (by omega : 0 < p-1)
    (regularPrimary P hw col colors high) (regularPrimary P' hw col' colors' high')
    (funext fun t => tests t.val t.property)
end TreeTests
#print axioms TreeTests.recoverPrimary
