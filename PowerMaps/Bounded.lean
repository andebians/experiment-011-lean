import PowerMaps.TreeRecovery
import PowerMaps.Moments
namespace TreeTests
open Test

variable {C X Y : Type} [DecidableEq C]
def glue (l : List (Test C)) := l.foldr join unit

-- At most one edge out of the test root, b edges at its child and w below.
def allowed (w : ℕ) : ℕ → ℕ → Test C → Prop
  | 0, _, t => ∃ c, t = mark c
  | k+1, b, t => (∃ c, t = mark c) ∨
      ∃ l : List (Test C), l.length ≤ b ∧ (∀ z ∈ l, allowed w k w z) ∧ t = branch (glue l)

def prof (S : System X C) (k w b : ℕ) (x : X) :
    {t : Test C // allowed w k b t} → ℤ := fun t => count S x t.val

omit [DecidableEq C] in
theorem cover {k w b : ℕ} (bw : w ≤ b) (t : Test C)
    (ht : allowed w k w t) : allowed w (k+1) b t := by
  induction k generalizing b t with
  | zero => exact Or.inl ht
  | succ k ih =>
    rcases ht with h|⟨l,hl,ok,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨l,hl.trans bw,fun z hz => ih le_rfl z (ok z hz),rfl⟩

theorem branchSum (S : System X C) (x : X) (a : Test C) :
    count S x (branch a) = ∑ i ∈ S.child x, count S i a := by
  rw [count]; exact Finset.sum_coe_sort _ (fun i => count S i a)

private theorem glued (S : System X C) (x : X) (k w : ℕ)
    (l : List {t : Test C // allowed w k w t}) :
    count S x (glue (l.map Subtype.val)) = Moments.mon l (prof S k w w x) := by
  induction l with
  | nil => simp [glue,count,Moments.mon]
  | cons t l ih =>
    change count S x (join t.val (glue (l.map Subtype.val))) = _
    rw [count,ih]; rfl

def Compressed {Z : Type} (m b : ℕ) (v : Multiset Z) :=
  ∃ u : Multiset Z, u.card ≤ b ∧ v = m • u

private theorem localMatch {S : System X C} {T : System Y C} {x : X} {y : Y}
    {k w b m : ℕ} (hm : 0 < m) (same : prof S (k+1) w b x = prof T (k+1) w b y)
    (A : Finset X) (B : Finset Y)
    (drop : ∀ t, allowed w (k+1) b (branch t) →
      count S x (branch t) = count T y (branch t) →
      ∑ z ∈ A, count S z t = ∑ z ∈ B, count T z t)
    (ca : Compressed m b (A.val.map (prof S k w w)))
    (cb : Compressed m b (B.val.map (prof T k w w))) :
    A.val.map (prof S k w w) = B.val.map (prof T k w w) := by
  obtain ⟨u,hu,eu⟩ := ca
  obtain ⟨v,_,ev⟩ := cb
  rw [eu,ev]
  congr 1
  apply Moments.identify
  intro l hl
  let t := glue (l.map Subtype.val)
  have ok : allowed w (k+1) b (branch t) := by
    refine Or.inr ⟨l.map Subtype.val,by simpa using hl.trans hu,?_,rfl⟩
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact i.property
  have e := drop t ok (congrFun same ⟨_,ok⟩)
  have ar {Z : Type} (U : System Z C) (F : Finset Z) :
      ∑ z ∈ F, count U z t =
        ((F.val.map (prof U k w w)).map (Moments.mon l)).sum := by
    simp only [t,glued,Finset.sum_eq_multiset_sum,Multiset.map_map,Function.comp_def]
  rw [ar,ar,eu,ev,Multiset.map_nsmul,Multiset.map_nsmul,Multiset.sum_nsmul,Multiset.sum_nsmul,
    nsmul_eq_mul,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (by positivity) e

private theorem project {Z : Type} (A : Finset X) (B : Finset Y)
    (f : X → Z) (g : Y → Z) (u : X → ℤ) (v : Y → ℤ)
    (eq : A.val.map f = B.val.map g)
    (step : ∀ a ∈ A, ∀ b ∈ B, f a = g b → u a = v b) :
    ∑ a ∈ A, u a = ∑ b ∈ B, v b := by
  classical
  let F (z : Z) := if h : ∃ a ∈ A, f a = z then u h.choose else 0
  have right (b) (hb : b ∈ B) : F (g b) = v b := by
    have h : ∃ a ∈ A, f a = g b := Multiset.mem_map.mp (eq.symm ▸
      (show g b ∈ B.val.map g from Multiset.mem_map.mpr ⟨b,hb,rfl⟩))
    simp only [F,h,↓reduceDIte]
    exact step _ h.choose_spec.1 b hb h.choose_spec.2
  have left (a) (ha : a ∈ A) : F (f a) = u a := by
    have h : f a ∈ A.val.map f := Multiset.mem_map.mpr ⟨a,ha,rfl⟩
    rw [eq] at h
    obtain ⟨b,hb,hf⟩ := Multiset.mem_map.mp h
    rw [← hf,right b hb,step a ha b hb hf.symm]
  calc
    _ = ∑ a ∈ A, F (f a) := Finset.sum_congr rfl fun a ha => (left a ha).symm
    _ = ∑ b ∈ B, F (g b) := by
      simpa only [Finset.sum_eq_multiset_sum,Multiset.map_map,Function.comp_def] using
        congrArg (fun s : Multiset Z => (s.map F).sum) eq
    _ = _ := Finset.sum_congr rfl right

private theorem finish {S : System X C} {T : System Y C} {x : X} {y : Y}
    (markEq : ∀ c, count S x (mark c) = count T y (mark c))
    (br : ∀ a, count S x a = count T y a →
      count S x (branch a) = count T y (branch a)) : count S x = count T y := by
  funext t
  induction t with
  | unit => simp [count]
  | mark c => exact markEq c
  | join a b ih ik => rw [count,count,ih,ik]
  | branch a ih => exact br a ih

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Regular (S : System X C) (r : X) (w b m d : ℕ) :=
  (∀ k, Compressed d b (((S.child r).erase r).val.map (prof S k w w))) ∧
  ∀ x, x ≠ r → ∀ k, Compressed m w ((S.child x).val.map (prof S k w w))

theorem bounded (S : System X C) (T : System Y C) (p : X → X) (q : Y → Y)
    (edges : ∀ x z, z ∈ S.child x ↔ p z = x)
    (edges' : ∀ y z, z ∈ T.child y ↔ q z = y)
    (r : X) (s : Y) (fix : p r = r) (fix' : q s = s) (N : ℕ)
    (nil : ∀ x, p^[N+1] x = r) (nil' : ∀ y, q^[N+1] y = s)
    (size : Fintype.card X = Fintype.card Y)
    {w b m d : ℕ} (bw : w ≤ b) (hm : 0 < m) (hd : 0 < d)
    (rs : Regular S r w b m d) (rt : Regular T s w b m d)
    (root : prof S (N+1) w b r = prof T (N+1) w b s) :
    ∃ f : X ≃ Y, f r = s ∧ (∀ x, f (p x) = q (f x)) ∧ ∀ x, S.color x = T.color (f x) := by
  have go (k : ℕ) (x : X) (y : Y)
      (hx : ∀ a, p^[k+1] a ≠ x) (hy : ∀ b, q^[k+1] b ≠ y)
      (eq : prof S k w w x = prof T k w w y) : count S x = count T y := by
    have xx : x ≠ r := fun h => hx r ((Function.iterate_fixed fix _).trans h.symm)
    have yy : y ≠ s := fun h => hy s ((Function.iterate_fixed fix' _).trans h.symm)
    induction k generalizing x y with
    | zero =>
      apply finish (fun c => congrFun eq ⟨mark c,⟨c,rfl⟩⟩)
      intro t _
      have e : S.child x = ∅ := Finset.eq_empty_of_forall_notMem fun z h => hx z ((edges _ _).mp h)
      have e' : T.child y = ∅ := Finset.eq_empty_of_forall_notMem fun z h => hy z ((edges' _ _).mp h)
      simp [branchSum,e,e']
    | succ k ih =>
      apply finish (fun c => congrFun eq ⟨mark c,Or.inl ⟨c,rfl⟩⟩)
      intro t _
      have same := localMatch hm eq (S.child x) (T.child y)
        (fun _ _ e => by simpa only [branchSum] using e) (rs.2 _ xx k) (rt.2 _ yy k)
      rw [branchSum,branchSum]
      apply project _ _ _ _ _ _ same
      intro a ha b hb h
      have ea := (edges _ _).mp ha
      have eb := (edges' _ _).mp hb
      have na : ∀ z, p^[k+1] z ≠ a := fun z e => hx z
        (by rw [Function.iterate_succ_apply',e,ea])
      have nb : ∀ z, q^[k+1] z ≠ b := fun z e => hy z
        (by rw [Function.iterate_succ_apply',e,eb])
      exact congrFun (ih a b na nb h (fun e => xx (ea.symm.trans (e ▸ fix)))
        (fun e => yy (eb.symm.trans (e ▸ fix')))) t
  apply recover S T p q edges edges' r s fix (N+1) nil nil' size
  have ir := (edges r r).mpr fix
  have is' := (edges' s s).mpr fix'
  have childEq := localMatch hd root ((S.child r).erase r) ((T.child s).erase s)
    (by
      intro t ok e
      rw [branchSum,branchSum,← Finset.sum_erase_add _ _ ir,← Finset.sum_erase_add _ _ is'] at e
      obtain ⟨l,_,h,rfl⟩ := (show ∃ l : List (Test C), l.length ≤ b ∧
          (∀ z ∈ l, allowed w N w z) ∧ t = glue l from by
        rcases ok with ⟨c,h⟩|⟨l,hl,h,he⟩
        · cases h
        · exact ⟨l,hl,h,Test.branch.inj he⟩)
      have loop (u : List (Test C)) (hu : ∀ z ∈ u, allowed w N w z) :
          count S r (glue u) = count T s (glue u) := by
        induction u with
        | nil => simp [glue,count]
        | cons z zs ih =>
          have a : count S r z = count T s z := congrFun root ⟨z,cover bw _ (hu z (by simp))⟩
          change count S r (join z (glue zs)) = count T s (join z (glue zs))
          rw [count,count,a,ih (fun i hi => hu i (by simp [hi]))]
      rw [loop l h] at e
      exact add_right_cancel e)
    (rs.1 N) (rt.1 N)
  apply finish (fun c => congrFun root ⟨mark c,Or.inl ⟨c,rfl⟩⟩)
  intro t ih
  rw [branchSum,branchSum,← Finset.sum_erase_add _ _ ir,← Finset.sum_erase_add _ _ is',ih]
  congr 1
  apply project _ _ _ _ _ _ childEq
  intro a ha b hb h
  exact congrFun (go N a b (fun z e => (Finset.mem_erase.mp ha).1 (e.symm.trans (nil z)))
    (fun z e => (Finset.mem_erase.mp hb).1 (e.symm.trans (nil' z))) h) t
end TreeTests
#print axioms TreeTests.bounded
