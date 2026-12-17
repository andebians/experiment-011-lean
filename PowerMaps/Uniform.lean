import PowerMaps.Breadth
namespace TreeTests
open Test
open scoped Classical
variable {G H A : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [CommGroup H] [Fintype H] [DecidableEq H] {p : ℕ} [hp : Fact p.Prime]
  {n : ℕ} {c : G → Set A} {d : H → Set A}

def Dom (n : ℕ) (c : G → Set A) (d : H → Set A) (t u : Test (Set A)) :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (∀ x, a * contains n c x u = b * contains n c x t) ∧
    ∀ y, b * contains n d y t ≤ a * contains n d y u

theorem Dom.refl (t : Test (Set A)) : Dom n c d t t :=
  ⟨1,1,by decide,by decide,fun _ => rfl,fun _ => le_rfl⟩

theorem Dom.trans {t u v : Test (Set A)} (h : Dom n c d t u) (k : Dom n c d u v) :
    Dom n c d t v := by
  obtain ⟨a,b,ha,hb,e,m⟩ := h
  obtain ⟨i,j,hi,hj,f,o⟩ := k
  refine ⟨a*i,j*b,by positivity,by positivity,fun x => ?_,fun y => ?_⟩
  · rw [mul_assoc,f,mul_left_comm,e,mul_assoc]
  · rw [mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (m y) hj.le).trans
      ((mul_left_comm j a _).le.trans (mul_le_mul_of_nonneg_left (o y) ha.le))

theorem Dom.joined {t u v w : Test (Set A)} (h : Dom n c d t u) (k : Dom n c d v w)
    (pos : ∀ z a, 0 ≤ contains n d z a) : Dom n c d (join t v) (join u w) := by
  obtain ⟨a,b,ha,hb,e,m⟩ := h
  obtain ⟨i,j,hi,hj,f,o⟩ := k
  refine ⟨a*i,b*j,by positivity,by positivity,fun x => ?_,fun y => ?_⟩
  · rw [contains,contains,mul_mul_mul_comm a,mul_mul_mul_comm b,e,f]
  · rw [contains,contains,mul_mul_mul_comm b,mul_mul_mul_comm a]
    exact mul_le_mul (m y) (o y) (mul_nonneg hj.le (pos _ _)) (mul_nonneg ha.le (pos _ _))

theorem Dom.edge {t u : Test (Set A)} (h : Dom n c d t u) : Dom n c d (branch t) (branch u) := by
  obtain ⟨a,b,ha,hb,e,m⟩ := h
  refine ⟨a,b,ha,hb,fun x => ?_,fun y => ?_⟩
  · rw [contains,contains,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by split <;> simp [e]
  · rw [contains,contains,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => by split <;> simp [m]

private theorem compress (P : IsPGroup p G) (P' : IsPGroup p H)
    (st : Stable c) (st' : Stable d) {r k : ℕ} (bound : Nat.log p (degree G p) ≤ r)
    (same : ∀ t, allowed r k r t → contains n c 1 t = contains n d 1 t)
    (l : List (Test (Set A))) (ok : ∀ z ∈ l, allowed r k r z) :
    ∃ u : List (Test (Set A)), u ⊆ l ∧ u.length ≤ r ∧ Dom n c d (glue l) (glue u) := by
  obtain ⟨f,hf⟩ := support P c st n
  obtain ⟨g,hg⟩ := support P' d st' n
  obtain ⟨u,sub,len,eq⟩ := breadth P f l
  have root (v : List (Test (Set A))) (h : v ⊆ l) :
      contains n c 1 (glue v) = contains n d 1 (glue v) := by
    induction v with
    | nil => rfl
    | cons z v ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp h
      change contains n c 1 (join z (glue v)) = contains n d 1 (join z (glue v))
      rw [contains,contains,same _ (ok _ a),ih b]
  refine ⟨u,sub,len.trans bound,contains n c 1 (glue l),contains n c 1 (glue u),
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

theorem dominate (P : IsPGroup p G) (P' : IsPGroup p H)
    (st : Stable c) (st' : Stable d) {r k w b : ℕ} (bound : Nat.log p (degree G p) ≤ r)
    (same : ∀ t, allowed r k r t → contains n c 1 t = contains n d 1 t)
    (t : Test (Set A)) (ok : allowed w k b t) :
    ∃ u, allowed r k r u ∧ Dom n c d t u := by
  induction k generalizing t b with
  | zero => exact ⟨t,ok,Dom.refl _⟩
  | succ k ih =>
    rcases ok with h|⟨l,len0,ok,rfl⟩
    · exact ⟨_,Or.inl h,Dom.refl _⟩
    clear len0
    have low (t) (h : allowed r k r t) := same t (widen _ h)
    obtain ⟨g,hg⟩ := support P' d st' n
    have pos (z a) : 0 ≤ contains n d z a := by
      rw [(hg a).2 z]; split; exact (hg _).1.le; exact le_rfl
    have lift : ∃ v : List (Test (Set A)), (∀ z ∈ v, allowed r k r z) ∧ Dom n c d (glue l) (glue v) := by
      induction l with
      | nil => exact ⟨[],by simp,Dom.refl _⟩
      | cons z l h =>
        obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
        obtain ⟨v,hv,e⟩ := h b
        obtain ⟨u,hu,f⟩ := ih low z a
        exact ⟨u::v,List.forall_mem_cons.mpr ⟨hu,hv⟩,f.joined e pos⟩
    obtain ⟨v,hv,e⟩ := lift
    obtain ⟨u,sub,len,h⟩ := compress P P' st st' bound low v hv
    exact ⟨_,Or.inr ⟨u,len,fun z hz => hv z (sub hz),rfl⟩,(e.trans h).edge⟩
end TreeTests
#print axioms TreeTests.dominate

namespace TreeTests
open scoped Classical
variable {G H A : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [CommGroup H] [Fintype H] [DecidableEq H] {p : ℕ} [hp : Fact p.Prime]
  {n : ℕ} {c : G → Set A} {d : H → Set A}

theorem compareCounts (P : IsPGroup p G) (P' : IsPGroup p H)
    (st : Stable c) (st' : Stable d) {r k w b : ℕ} (bound : Nat.log p (degree G p) ≤ r)
    (same : ∀ t, allowed r k r t → contains n c 1 t = contains n d 1 t)
    (t : Test (Set A)) (ok : allowed w k b t) : contains n d 1 t ≤ contains n c 1 t := by
  obtain ⟨u,hu,a,b,_,hb,e,h⟩ := dominate P P' st st' bound same t ok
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

theorem rankComplement (p w N D : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (tests : ∀ i (t u : Test (Set A)), allowed (Nat.log (p i) (D i)) (N i+1) (Nat.log (p i) (D i)) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x) := by
  apply complement p w N D V prime inj decomp cop P P' c d stab stab' high high' kill kill' size
  intro i t u ht hu
  have : Fact (p i).Prime := ⟨prime i⟩
  have eq (z : Test (Set A)) (hz : allowed (Nat.log (p i) (D i)) (N i+1) (Nat.log (p i) (D i)) z) :
      contains V (c i) 1 z = contains V (d i) 1 z := by
    rw [extract p prime inj P c stab V z i,extract p prime inj P' d stab' V z i,tests i z z hz rfl]
  have le := compareCounts (P i) (P' i) (stab i) (stab' i)
    (Nat.log_mono_right (high i)) eq u (sameShape ht hu)
  have ge := compareCounts (P' i) (P i) (stab' i) (stab i)
    (Nat.log_mono_right (high' i)) (fun z hz => (eq z hz).symm) u (sameShape ht hu)
  have r := le_antisymm ge le
  rw [extract p prime inj P c stab V u i,extract p prime inj P' d stab' V u i] at r
  exact (pow_right_strictMono₀ (by exact_mod_cast (prime i).one_lt : (1 : ℤ) < p i)).injective r
end TreeTests
#print axioms TreeTests.rankComplement
