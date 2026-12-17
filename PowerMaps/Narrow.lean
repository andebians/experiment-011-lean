import PowerMaps.Complement
import PowerMaps.RankMeet
namespace TreeTests
open Test
open scoped Classical
variable {A G H : Type} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] {p : ℕ} [hp : Fact p.Prime]

theorem support (P : IsPGroup p G) (c : G → Set A) (s : Stable c) (n : ℕ) :
    ∃ f : Test (Set A) → Subgroup G, ∀ t, 0 < contains n c 1 t ∧
      ∀ x, contains n c x t = if x ∈ f t then contains n c 1 t else 0 := by
  choose f k e using fun t => mass P c s n t
  refine ⟨f,fun t => ?_⟩
  have one : contains n c 1 t = (p : ℤ)^k t := by simpa using e t 1
  rw [one]
  have := hp.out.pos
  exact ⟨by positivity,e t⟩

theorem glueSupport (c : G → Set A) (n : ℕ) (f : Test (Set A) → Subgroup G)
    (e : ∀ t, 0 < contains n c 1 t ∧
      ∀ x, contains n c x t = if x ∈ f t then contains n c 1 t else 0)
    (l : List (Test (Set A))) (x : G) : contains n c x (glue l) =
      if x ∈ meetList f l then contains n c 1 (glue l) else 0 := by
    induction l with
    | nil => simp [glue,contains,meetList]
    | cons t l ih =>
      change contains n c x (join t (glue l)) = if x ∈ f t ⊓ meetList f l then
        contains n c 1 (join t (glue l)) else 0
      rw [contains,contains,(e t).2 x,ih]
      by_cases h : x ∈ f t <;> by_cases k : x ∈ meetList f l <;> simp [h,k]

private theorem value (c : G → Set A) (n : ℕ) (f : Test (Set A) → Subgroup G)
    (e : ∀ t, 0 < contains n c 1 t ∧
      ∀ x, contains n c x t = if x ∈ f t then contains n c 1 t else 0)
    (l : List (Test (Set A))) :
    contains n c 1 (branch (glue l)) = Nat.card ↥((powMonoidHom (α := G) n).ker ⊓ meetList f l) *
      contains n c 1 (glue l) := by
  have g := glueSupport c n f e l
  let L := (powMonoidHom (α := G) n).ker ⊓ meetList f l
  rw [contains]
  calc
    _ = ∑ x : G, (if x ∈ L then (1 : ℤ) else 0) * contains n c 1 (glue l) := by
      apply Finset.sum_congr rfl
      intro x _
      have hl : x ∈ L ↔ x^n = 1 ∧ x ∈ meetList f l := Iff.rfl
      rw [g x]
      by_cases a : x^n = 1 <;> simp [hl,a]
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_boole]
      have h : Nat.card L = (Finset.univ.filter fun x => x ∈ L).card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype (fun x => x ∈ L)
      rw [show (powMonoidHom (α := G) n).ker ⊓ meetList f l = L from rfl,h]


theorem widen {k w b : ℕ} (t : Test (Set A)) (ok : allowed w k b t) :
    allowed w (k+1) b t := by
  cases k with
  | zero => exact Or.inl ok
  | succ k =>
    rcases ok with h|⟨l,hl,h,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨l,hl,fun z hz => cover le_rfl _ (h z hz),rfl⟩

private theorem shrink {D w b k n : ℕ} (P : IsPGroup p G) (P' : IsPGroup p H)
    (c : G → Set A) (d : H → Set A) (s : Stable c) (s' : Stable d)
    (high : degree G n ≤ D) (high' : degree H n ≤ D)
    (small : ∀ t, allowed w k (Nat.log p D) t → contains n c 1 t = contains n d 1 t)
    (t : Test (Set A)) (ht : allowed w k b t) :
    contains n c 1 t = contains n d 1 t := by
  induction k generalizing t b with
  | zero => exact small t ht
  | succ k ih =>
    rcases ht with h|⟨l,_,ok,rfl⟩
    · exact small t (Or.inl h)
    obtain ⟨f,hf⟩ := support P c s n
    obtain ⟨g,hg⟩ := support P' d s' n
    let K := (powMonoidHom (α := G) n).ker
    let L := (powMonoidHom (α := H) n).ker
    have constant (u : List (Test (Set A))) (sub : u ⊆ l) :
        contains n c 1 (glue u) = contains n d 1 (glue u) := by
      induction u with
      | nil => simp [glue,contains]
      | cons a u iu =>
        obtain ⟨ha,hu⟩ := List.cons_subset.mp sub
        have eq := ih (fun z hz => small z (widen z hz)) a (ok a ha)
        change contains n c 1 (join a (glue u)) = contains n d 1 (join a (glue u))
        rw [contains,contains,eq,iu hu]
    have same (u : List (Test (Set A))) (sub : u ⊆ l) (bd : u.length ≤ Nat.log p D) :
        Nat.card ↥(K ⊓ meetList f u) = Nat.card ↥(L ⊓ meetList g u) := by
      have e := small (branch (glue u)) (Or.inr ⟨u,bd,fun z hz => ok z (sub hz),rfl⟩)
      rw [value c n f hf,value d n g hg,← constant u sub] at e
      exact Int.ofNat_inj.mp (mul_right_cancel₀ (hf (glue u)).1.ne' e)
    obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp (P.to_subgroup K)
    obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp (P'.to_subgroup L)
    obtain ⟨u,hu,bu,eu⟩ := shortMeet P f l K i hi
    obtain ⟨v,hv,bv,ev⟩ := shortMeet P' g l L j hj
    have left := same u hu (bu.trans (Nat.le_log_of_pow_le hp.out.one_lt (hi.symm.le.trans high)))
    have right := same v hv (bv.trans (Nat.le_log_of_pow_le hp.out.one_lt (hj.symm.le.trans high')))
    rw [eu] at left
    rw [ev] at right
    have mono {Z : Type} [CommGroup Z] (a : Test (Set A) → Subgroup Z)
        (u : List (Test (Set A))) (sub : u ⊆ l) : meetList a l ≤ meetList a u :=
      fun x hx => (meetMem a u x).mpr fun y hy => (meetMem a l x).mp hx y (sub hy)
    have card : Nat.card ↥(K ⊓ meetList f l) = Nat.card ↥(L ⊓ meetList g l) := by
      apply le_antisymm
      · rw [← right]; exact Subgroup.card_le_of_le (inf_le_inf_left K (mono f v hv))
      · rw [left]; exact Subgroup.card_le_of_le (inf_le_inf_left L (mono g u hu))
    rw [value c n f hf,value d n g hg,constant l (by rfl)]
    exact congrArg (fun z : ℕ => (z : ℤ) * contains n d 1 (glue l)) card

private theorem shapeGlue (l : List (Test (Set A))) (u : Test (Set A)) (h : shape u = shape (glue l)) :
    ∃ v : List (Test (Set A)), u = glue v ∧ v.length = l.length ∧
      ∀ z ∈ v, ∃ a ∈ l, shape z = shape a := by
  induction l generalizing u with
  | nil =>
    cases u <;> simp [glue,shape] at h
    exact ⟨[],rfl,rfl,by simp⟩
  | cons a l ih =>
    change shape u = join (shape a) (shape (glue l)) at h
    cases u <;> simp only [shape,Test.join.injEq,reduceCtorEq] at h
    rename_i x y
    obtain ⟨v,rfl,len,ok⟩ := ih y h.2
    refine ⟨x::v,rfl,by simp [len],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨a,by simp,h.1⟩
    obtain ⟨b,hb,eq⟩ := ok z hz
    exact ⟨b,by simp [hb],eq⟩

theorem sameShape {w b k : ℕ} {t u : Test (Set A)}
    (ok : allowed w k b t) (h : shape u = shape t) : allowed w k b u := by
  induction k generalizing b t u with
  | zero =>
    obtain ⟨c,rfl⟩ := ok
    cases u <;> simp [shape] at h
    exact ⟨_,rfl⟩
  | succ k ih =>
    rcases ok with ⟨c,rfl⟩|⟨l,hl,hz,rfl⟩
    · cases u <;> simp [shape] at h
      exact Or.inl ⟨_,rfl⟩
    cases u <;> simp only [shape,Test.branch.injEq,reduceCtorEq] at h
    obtain ⟨v,rfl,len,ok⟩ := shapeGlue l _ h
    refine Or.inr ⟨v,len.le.trans hl,?_,rfl⟩
    intro z h
    obtain ⟨a,ha,e⟩ := ok z h
    exact ih (hz a ha) e
end TreeTests
namespace TreeTests
open scoped Classical
variable {A : Type}
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {B B' : I → Type} [∀ i, CommGroup (B i)] [∀ i, CommGroup (B' i)]
  [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (B' i)]

theorem narrowComplement (p w N D : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (tests : ∀ i (t u : Test (Set A)), allowed (D i/p i) (N i+1) (Nat.log (p i) (D i)) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x) := by
  apply complement p w N D V prime inj decomp cop P P' c d stab stab' high high' kill kill' size
  intro i t u ht hu
  have : Fact (p i).Prime := ⟨prime i⟩
  have eq (z : Test (Set A)) (hz : allowed (D i/p i) (N i+1) (Nat.log (p i) (D i)) z) :
      contains V (c i) 1 z = contains V (d i) 1 z := by
    rw [extract p prime inj P c stab V z i,extract p prime inj P' d stab' V z i,tests i z z hz rfl]
  have left : degree (B i) V ≤ D i := by rw [decomp i,kernelSize (P i) (cop i)]; exact high i
  have right : degree (B' i) V ≤ D i := by rw [decomp i,kernelSize (P' i) (cop i)]; exact high' i
  have r := shrink (P i) (P' i) (c i) (d i) (stab i) (stab' i) left right eq u (sameShape ht hu)
  rw [extract p prime inj P c stab V u i,extract p prime inj P' d stab' V u i] at r
  exact (pow_right_strictMono₀ (by exact_mod_cast (prime i).one_lt : (1 : ℤ) < p i)).injective r
end TreeTests
#print axioms TreeTests.narrowComplement
