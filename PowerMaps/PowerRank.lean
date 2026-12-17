import PowerMaps.PowerWidth
namespace TreeTests
open Test
open scoped Classical
variable {G H A : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [CommGroup H] [Fintype H] [DecidableEq H] {p : ℕ} [hp : Fact p.Prime]
  {n : ℕ} {c : G → Set A} {d : H → Set A}

private theorem trimBranches (P : IsPGroup p G) (P' : IsPGroup p H)
    (st : Stable c) (st' : Stable d) {r k w : ℕ} (bound : powerRank G p ≤ r)
    (dv : p ∣ n) (height : 0 < r ∨ k+1 ≤ 1)
    (same : ∀ t, thin r w k t → contains n c 1 t = contains n d 1 t)
    (l : List (Test (Set A))) (ok : ∀ z ∈ l, thin r w k z) :
    ∃ u : List (Test (Set A)), u ⊆ l ∧ u.length ≤ l.length ∧ (u.filter isEdge).length ≤ r ∧ Dom n c d (glue l) (glue u) := by
  obtain ⟨f,hf⟩ := support P c st n
  obtain ⟨g,hg⟩ := support P' d st' n
  have range (t : Test (Set A)) (he : isEdge t = true) : f t ≤ powerPart G p := by
    cases t with
    | branch t =>
      intro x hx
      by_contra no
      have z : contains n c x (branch t) = 0 := by
        rw [contains]
        apply Finset.sum_eq_zero
        intro y _
        split
        · next e =>
          obtain ⟨j,hj⟩ := dv
          exact False.elim (no ⟨y^j,by change (y^j)^p = x; rw [← pow_mul,mul_comm,← hj,e]⟩)
        · rfl
      simp only [(hf _).2 x,hx,↓reduceIte] at z
      exact (hf _).1.ne' z
    | _ => cases he
  have pos : 0 < r ∨ l.filter isEdge = [] := by
    rcases height with h|h
    · exact Or.inl h
    right
    rcases k with _|k
    · apply List.filter_eq_nil_iff.mpr
      intro z hz
      obtain ⟨a,rfl⟩ := ok z hz
      simp [isEdge]
    · omega
  obtain ⟨u,sub,len,width,eq⟩ := prune P f range l bound pos
  have root (v : List (Test (Set A))) (h : v ⊆ l) :
      contains n c 1 (glue v) = contains n d 1 (glue v) := by
    induction v with
    | nil => rfl
    | cons z v ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp h
      change contains n c 1 (join z (glue v)) = contains n d 1 (join z (glue v))
      rw [contains,contains,same _ (ok _ a),ih b]
  refine ⟨u,sub,len,width,contains n c 1 (glue l),contains n c 1 (glue u),
    (hf _).1,(hf _).1,fun x => ?_,fun y => ?_⟩
  · rw [glueSupport c n f hf u x,glueSupport c n f hf l x,eq]
    split <;> ring
  · rw [root u sub,root l (by rfl),glueSupport d n g hg l y,glueSupport d n g hg u y]
    by_cases a : y ∈ meetList g l
    · have b := (meetMem g u y).mpr fun z hz => (meetMem g l y).mp a z (sub hz)
      simp [a,b,mul_comm]
    · simp only [a,↓reduceIte,mul_zero]
      split
      · exact mul_nonneg (hg _).1.le (hg _).1.le
      · simp

theorem thinDom (P : IsPGroup p G) (P' : IsPGroup p H)
    (st : Stable c) (st' : Stable d) {r k w : ℕ} (bound : powerRank G p ≤ r)
    (dv : p ∣ n) (height : 0 < r ∨ k ≤ 1)
    (same : ∀ t, thin r w k t → contains n c 1 t = contains n d 1 t)
    (t : Test (Set A)) (ok : allowed w k w t) :
    ∃ u, thin r w k u ∧ Dom n c d t u := by
  induction k generalizing t with
  | zero => exact ⟨t,ok,Dom.refl _⟩
  | succ k ih =>
    rcases ok with h|⟨l,len0,ok,rfl⟩
    · exact ⟨_,Or.inl h,Dom.refl _⟩

    have low (t) (h : thin r w k t) := same t (thinUp h)
    obtain ⟨g,hg⟩ := support P' d st' n
    have pos (z a) : 0 ≤ contains n d z a := by
      rw [(hg a).2 z]; split; exact (hg _).1.le; exact le_rfl
    have lift : ∃ v : List (Test (Set A)), v.length ≤ l.length ∧ (∀ z ∈ v, thin r w k z) ∧ Dom n c d (glue l) (glue v) := by
      clear len0
      induction l with
      | nil => exact ⟨[],le_rfl,by simp,Dom.refl _⟩
      | cons z l h =>
        obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
        obtain ⟨v,lv,hv,e⟩ := h b
        obtain ⟨u,hu,f⟩ := ih (by omega) low z a
        exact ⟨u::v,by simpa using lv,List.forall_mem_cons.mpr ⟨hu,hv⟩,f.joined e pos⟩
    obtain ⟨v,lv,hv,e⟩ := lift
    obtain ⟨u,sub,len,width,h⟩ := trimBranches P P' st st' bound dv height low v hv
    exact ⟨_,Or.inr ⟨u,len.trans (lv.trans len0),width,fun z hz => hv z (sub hz),rfl⟩,(e.trans h).edge⟩
end TreeTests
#print axioms TreeTests.thinDom

namespace TreeTests
open scoped Classical
variable {G H A : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [CommGroup H] [Fintype H] [DecidableEq H] {p : ℕ} [hp : Fact p.Prime]
  {n : ℕ} {c : G → Set A} {d : H → Set A}

theorem thinCompare (P : IsPGroup p G) (P' : IsPGroup p H)
    (st : Stable c) (st' : Stable d) {r k w : ℕ} (bound : powerRank G p ≤ r)
    (dv : p ∣ n) (height : 0 < r ∨ k ≤ 1)
    (same : ∀ t, thin r w k t → contains n c 1 t = contains n d 1 t)
    (t : Test (Set A)) (ok : allowed w k w t) : contains n d 1 t ≤ contains n c 1 t := by
  obtain ⟨u,hu,a,b,_,hb,e,h⟩ := thinDom P P' st st' bound dv height same t ok
  have z := h 1
  rw [← same u hu,e] at z
  exact le_of_mul_le_mul_left z hb
end TreeTests
namespace TreeTests
open scoped Classical
variable {A : Type}
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {B B' : I → Type} [∀ i, CommGroup (B i)] [∀ i, CommGroup (B' i)]
  [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (B' i)]

theorem powerRankComplement (p w N D R : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (r1 : ∀ i, powerRank (B i) (p i) ≤ R i)
    (r2 : ∀ i, powerRank (B' i) (p i) ≤ R i)
    (height : ∀ i, 0 < R i ∨ N i + 1 ≤ 1)
    (tests : ∀ i (t u : Test (Set A)), thin (R i) (Nat.log (p i) (D i)) (N i+1) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x) := by
  apply rankComplement p w N D V prime inj decomp cop P P' c d stab stab' high high' kill kill' size
  intro i t u ht hu
  have : Fact (p i).Prime := ⟨prime i⟩
  have eq (z : Test (Set A)) (hz : thin (R i) (Nat.log (p i) (D i)) (N i+1) z) :
      contains V (c i) 1 z = contains V (d i) 1 z := by
    rw [extract p prime inj P c stab V z i,extract p prime inj P' d stab' V z i,tests i z z hz rfl]
  have dv : p i ∣ V := ⟨w i,decomp i⟩
  have le := thinCompare (P i) (P' i) (stab i) (stab' i)
    (r1 i) dv (height i) eq u (sameShape ht hu)
  have ge := thinCompare (P' i) (P i) (stab' i) (stab i)
    (r2 i) dv (height i) (fun z hz => (eq z hz).symm) u (sameShape ht hu)
  have r := le_antisymm ge le
  rw [extract p prime inj P c stab V u i,extract p prime inj P' d stab' V u i] at r
  exact (pow_right_strictMono₀ (by exact_mod_cast (prime i).one_lt : (1 : ℤ) < p i)).injective r
end TreeTests
#print axioms TreeTests.powerRankComplement
