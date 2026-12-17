import PowerMaps.PrimaryTrees

namespace TreeTests
variable {G H C : Type} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] [DecidableEq C]
  {p w N : ℕ} [fact : Fact p.Prime]

-- One exponent inverts a unit power on both sides, including at 1.
omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] fact in
private theorem undo {k : ℕ} (cp : p.Coprime k) (pos : 0 < p)
    (kg : ∀ x : G, x^(p^N) = 1) (kh : ∀ y : H, y^(p^N) = 1) :
    ∃ l : ℕ, (∀ x : G, (x^k)^l = x) ∧ (∀ y : H, (y^k)^l = y) := by
  have h := Nat.ModEq.pow_totient (cp.symm.pow_right N)
  have ht := Nat.totient_pos.mpr (pow_pos pos N)
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [hl,pow_succ] at h
  refine ⟨k^l,fun x => ?_,fun y => ?_⟩
  · rw [← pow_mul,mul_comm]; exact (pow_eq_pow_of_modEq h (kg x)).trans (pow_one _)
  · rw [← pow_mul,mul_comm]; exact (pow_eq_pow_of_modEq h (kh y)).trans (pow_one _)

structure Closed (S : System G C) (T : System H C) (R : Set (G × H)) : Prop where
  base : (1,1) ∈ R
  law : ∀ x y, (x,y) ∈ R → ∀ k : ℕ, (x^k,y^k) ∈ R
  unique : ∀ a b x y, (a,b) ∈ R → (x,y) ∈ R → (a = x ↔ b = y)
  same : ∀ x y, (x,y) ∈ R → count S x = count T y

private theorem extend (P : IsPGroup p G) (P' : IsPGroup p H)
    (hw : p.Coprime w) (kg : ∀ x : G, x^(p^N) = 1) (kh : ∀ y : H, y^(p^N) = 1)
    (col : G → C) (col' : H → C)
    (colors : ∀ a z : G, Subgroup.zpowers z = Subgroup.zpowers a → col z = col a)
    (colors' : ∀ a z : H, Subgroup.zpowers z = Subgroup.zpowers a → col' z = col' a)
    {R : Set (G × H)} (ok : Closed (primary col (p*w)) (primary col' (p*w)) R)
    (x : G) (y : H) (ux : ∀ b, (x,b) ∉ R) (uy : ∀ a, (a,y) ∉ R)
    (parent : (x^(p*w),y^(p*w)) ∈ R)
    (same : count (primary col (p*w)) x = count (primary col' (p*w)) y) :
    ∃ U, R ⊆ U ∧ (x,y) ∈ U ∧ Closed (primary col (p*w)) (primary col' (p*w)) U := by
  let U := {z : G × H | z ∈ R ∨ ∃ k : ℕ, z = (x^k,y^k)}
  have old (k : ℕ) (hk : p ∣ k) : (x^k,y^k) ∈ R := by
    obtain ⟨i,rfl⟩ := hk
    obtain ⟨l,a,b⟩ := undo hw fact.out.pos kg kh
    have h := ok.law _ _ parent (l*i)
    rwa [pow_mul x,pow_mul y,pow_mul _ l,pow_mul _ l,a,b,← pow_mul,← pow_mul] at h
  have new (k : ℕ) (hk : ¬ p ∣ k) :
      (∀ z, (x^k,z) ∉ R) ∧ (∀ z, (z,y^k) ∉ R) ∧
      Subgroup.zpowers (x^k) = Subgroup.zpowers x ∧ Subgroup.zpowers (y^k) = Subgroup.zpowers y := by
    obtain ⟨l,a,b⟩ := undo (fact.out.coprime_iff_not_dvd.mpr hk) fact.out.pos kg kh
    refine ⟨?_,?_,le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x k)) ?_,
      le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers y k)) ?_⟩
    · intro z h; have t := ok.law _ _ h l; rw [a] at t; exact ux _ t
    · intro z h; have t := ok.law _ _ h l; rw [b] at t; exact uy _ t
    · apply Subgroup.zpowers_le.mpr
      simpa only [a] using Subgroup.npow_mem_zpowers (x^k) l
    · apply Subgroup.zpowers_le.mpr
      simpa only [b] using Subgroup.npow_mem_zpowers (y^k) l
  have trivial (k : ℕ) : x^k = 1 ↔ y^k = 1 := by
    by_cases hk : p ∣ k
    · exact ok.unique _ _ _ _ (old k hk) ok.base
    · obtain ⟨a,b,_⟩ := new k hk
      exact ⟨fun h => (a 1 (by rw [h];exact ok.base)).elim,
        fun h => (b 1 (by rw [h];exact ok.base)).elim⟩
  have ord : orderOf x = orderOf y := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((trivial _).mpr (pow_orderOf_eq_one y)))
    (orderOf_dvd_of_pow_eq_one ((trivial _).mp (pow_orderOf_eq_one x)))
  have cross (a b) (h : (a,b) ∈ R) (k : ℕ) : a = x^k ↔ b = y^k := by
    by_cases hk : p ∣ k
    · exact ok.unique _ _ _ _ h (old k hk)
    · exact ⟨fun e => ((new k hk).1 b (e ▸ h)).elim,
        fun e => ((new k hk).2.1 a (e ▸ h)).elim⟩
  refine ⟨U,fun _ h => Or.inl h,Or.inr ⟨1,by simp⟩,Or.inl ok.base,?_,?_,?_⟩
  · intro a b h k
    rcases h with h|⟨i,e⟩
    · exact Or.inl (ok.law _ _ h _)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inr ⟨i*k,by simp [pow_mul]⟩
  · intro a b c d h j
    rcases h with h|⟨i,e⟩
    · rcases j with j|⟨k,t⟩
      · exact ok.unique _ _ _ _ h j
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj t; exact cross _ _ h k
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rcases j with j|⟨k,t⟩
      · exact ⟨fun h => ((cross _ _ j i).mp h.symm).symm,fun h => ((cross _ _ j i).mpr h.symm).symm⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
        rw [pow_eq_pow_iff_modEq,pow_eq_pow_iff_modEq,ord]
  · intro a b h
    rcases h with h|⟨i,e⟩
    · exact ok.same _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    by_cases hi : p ∣ i
    · exact ok.same _ _ (old i hi)
    · obtain ⟨_,_,hx,hy⟩ := new i hi
      rw [profileEq P col colors _ x _ hx,profileEq P' col' colors' _ y _ hy,same]

omit [CommGroup G] [CommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
private theorem profilesOfIso (S : System G C) (T : System H C)
    (f : G ≃ H) (edge : ∀ x y, y ∈ S.child x ↔ f y ∈ T.child (f x))
    (colors : ∀ x, S.color x = T.color (f x)) (x : G) : count S x = count T (f x) := by
  funext a
  induction a generalizing x with
  | unit => simp [count]
  | mark c => rw [count,count,colors]
  | join a b ih jh => rw [count,count,ih,jh]
  | branch a ih =>
    rw [count,count]
    exact Fintype.sum_equiv (f.subtypeEquiv (edge x)) _ _ (fun i => ih i.val)

theorem allPrimary (P : IsPGroup p G) (P' : IsPGroup p H) (hw : p.Coprime w)
    (col : G → C) (col' : H → C)
    (colors : ∀ a z : G, Subgroup.zpowers z = Subgroup.zpowers a → col z = col a)
    (colors' : ∀ a z : H, Subgroup.zpowers z = Subgroup.zpowers a → col' z = col' a)
    {D : ℕ} (high : degree G p ≤ D) (high' : degree H p ≤ D)
    (kill : ∀ x : G, x^(p^(N+1)) = 1) (kill' : ∀ x : H, x^(p^(N+1)) = 1)
    (size : Fintype.card G = Fintype.card H)
    (tests : ∀ t, allowed (D/p) (N+1) ((D-1)/(p-1)) t →
      count (primary col (p*w)) 1 t = count (primary col' (p*w)) 1 t) :
    ∃ f : G ≃ H, (∀ x (t : ℤ), f (x^t) = f x ^ t) ∧ ∀ x, col x = col' (f x) := by
  classical
  let S := primary col (p*w)
  let T := primary col' (p*w)
  obtain ⟨g,one,pg,cg⟩ := recoverPrimary P P' hw col col' colors colors' high high' kill kill' size tests
  have root : count S 1 = count T 1 := by
    have eq := profilesOfIso S T g (fun x y => by
      unfold S T
      rw [memChild,memChild,← pg,g.injective.eq_iff]) cg 1
    rwa [one] at eq
  have seed : Closed S T {(1,1)} := by
    constructor
    · exact Set.mem_singleton _
    · rintro x y h k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
      simp
    · intro a b x y h j
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp j)
      simp
    · intro a b h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
      exact root
  obtain ⟨R,ok,maximal⟩ := (Set.toFinite {R | Closed S T R}).exists_maximal
    (show Set.Nonempty {R | Closed S T R} from ⟨_,seed⟩)
  change Closed S T R at ok
  have complete (x : G) (a : G) (b : H) (ha : x^(p*w) = a) (h : (a,b) ∈ R) :
      ∃ y, (x,y) ∈ R := by
    by_contra! ux
    obtain ⟨e,he⟩ := (children S T a b (ok.same _ _ h)).2
    have hx : x ∈ S.child a := (memChild _ _ _ _).mpr ha
    have existsMatch : ∃ j : ↥(S.child a), (∀ z, (z,(e j).val) ∉ R) ∧
        count S x = count T (e j).val := by
      let F := {u : ↥(S.child a) // count S u.val = count S x}
      have bad : ¬ (∀ j : F, ∃ z, (z,(e j.val).val) ∈ R) := by
        intro full
        choose r hr using full
        have good (j : F) : r j ∈ S.child a := by
          apply (memChild _ _ _ _).mpr
          apply (ok.unique _ _ _ _ (ok.law _ _ (hr j) (p*w)) h).mpr
          exact (memChild _ _ _ _).mp (e j.val).property
        let d (j : F) : F := ⟨⟨r j,good j⟩,
          (ok.same _ _ (hr j)).trans ((he j.val).symm.trans j.property)⟩
        have inj : Function.Injective d := by
          intro j l hj
          have hval : r j = r l := congrArg (fun t : F => t.val.val) hj
          exact Subtype.ext (e.injective (Subtype.ext ((ok.unique _ _ _ _ (hr j) (hr l)).mp hval)))
        obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj ⟨⟨x,hx⟩,rfl⟩
        have eq : r j = x := congrArg (fun t : F => t.val.val) hj
        exact ux _ (eq ▸ hr j)
      push Not at bad
      obtain ⟨j,hj⟩ := bad
      exact ⟨j.val,hj,j.property.symm.trans (he _)⟩
    obtain ⟨j,hj,hc⟩ := existsMatch
    have parent : (x^(p*w),(e j).val^(p*w)) ∈ R := by
      rw [ha,(memChild _ _ _ _).mp (e j).property]; exact h
    obtain ⟨U,sub,new,cl⟩ := extend P P' hw kill kill' col col' colors colors' ok x _ ux hj parent hc
    exact ux _ (maximal cl sub new)
  have full (x : G) : ∃ y, (x,y) ∈ R := by
    suffices ∀ k z, (fun a : G => a^(p*w))^[k] z = 1 → ∃ y, (z,y) ∈ R from
      this _ x (killed kill x)
    intro k
    induction k with
    | zero =>
      intro z e; change z = 1 at e; subst z
      exact ⟨1,ok.base⟩
    | succ k ih =>
      intro z e
      obtain ⟨b,hb⟩ := ih (z^(p*w)) e
      exact complete z _ _ rfl hb
  choose f hf using full
  have inj : Function.Injective f := fun _ _ e => (ok.unique _ _ _ _ (hf _) (hf _)).mpr e
  have law (x : G) (k : ℕ) : f (x^k) = (f x)^k :=
    (ok.unique _ _ _ _ (hf _) (ok.law _ _ (hf x) k)).mp rfl
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),?_,
    fun x => (children S T _ _ (ok.same _ _ (hf x))).1⟩
  have inverse (x : G) : f x⁻¹ = (f x)⁻¹ := by
    have pos : 0 < p^(N+1) := pow_pos fact.out.pos _
    have a : x^(p^(N+1)-1) = x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [inv_mul_cancel,← pow_succ,Nat.sub_add_cancel pos,kill]
    have k := law x (p^(N+1)-1)
    rw [a] at k
    rw [k]
    apply mul_right_cancel (b := f x)
    rw [inv_mul_cancel,← pow_succ,Nat.sub_add_cancel pos,kill']
  intro x t
  change f (x^t) = f x ^ t
  cases t with
  | ofNat k => simpa using law x k
  | negSucc k => rw [zpow_negSucc,zpow_negSucc,inverse,law]
end TreeTests
#print axioms TreeTests.allPrimary
