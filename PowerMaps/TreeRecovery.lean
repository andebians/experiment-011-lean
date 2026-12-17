import PowerMaps.TreeTests

namespace TreeTests
variable {C X Y : Type} [DecidableEq C] [Fintype X] [Fintype Y]

-- Children include the fixed point itself at the root.
theorem recover (S : System X C) (T : System Y C) (p : X → X) (q : Y → Y)
    (edges : ∀ x z, z ∈ S.child x ↔ p z = x)
    (edges' : ∀ y z, z ∈ T.child y ↔ q z = y)
    (r : X) (s : Y) (fix : p r = r) (N : ℕ)
    (nil : ∀ x, p^[N] x = r) (nil' : ∀ y, q^[N] y = s)
    (size : Fintype.card X = Fintype.card Y)
    (root : count S r = count T s) :
    ∃ f : X ≃ Y, f r = s ∧ (∀ x, f (p x) = q (f x)) ∧ ∀ x, S.color x = T.color (f x) := by
  classical
  have pairing (x : X) (y : Y) (h : count S x = count T y) :=
    (children S T x y h).2
  choose e he using pairing
  let step (x : X) (y : Y) : Y :=
    if h : count S (p x) = count T y then
      (e (p x) y h ⟨x,(edges _ _).mpr rfl⟩).val else s
  have good (x y) (h : count S (p x) = count T y) :
      q (step x y) = y ∧ count S x = count T (step x y) := by
    unfold step
    simp only [h, ↓reduceDIte]
    exact ⟨(edges' _ _).mp (Subtype.property _), he _ _ h ⟨x,(edges _ _).mpr rfl⟩⟩
  have separate (x z : X) (y : Y) (h : count S (p x) = count T y)
      (hp : p x = p z) (eq : step x y = step z y) : x = z := by
    have hz : count S (p z) = count T y := by rwa [← hp]
    simp only [step,h,hz,↓reduceDIte] at eq
    have same (a b : X) (k : a = b) (ha : count S a = count T y)
        (hb : count S b = count T y) (u : ↥(S.child a)) (v : ↥(S.child b))
        (w : (e a y ha u).val = (e b y hb v).val) : u.val = v.val := by
      subst b
      exact congrArg Subtype.val ((e a y ha).injective (Subtype.ext w))
    exact same _ _ hp h hz ⟨x,(edges _ _).mpr rfl⟩ ⟨z,(edges _ _).mpr rfl⟩ eq
  have unique (y : Y) (hy : count S r = count T y) : y = s := by
    have path (n : ℕ) : ∃ z, q^[n] z = y ∧ count S r = count T z := by
      induction n with
      | zero => exact ⟨y,rfl,hy⟩
      | succ n ih =>
        obtain ⟨z,hz,hc⟩ := ih
        obtain ⟨hq,ht⟩ := good r z (by rwa [fix])
        exact ⟨step r z,by rw [Function.iterate_succ_apply,hq,hz],ht⟩
    obtain ⟨z,hz,_⟩ := path N
    exact hz.symm.trans (nil' z)
  let F : ℕ → X → Y := Nat.rec (fun _ => s) (fun _ prev x => step x (prev (p x)))
  have recF (n : ℕ) (x : X) : F (n+1) x = step x (F n (p x)) := rfl
  have stable (n : ℕ) (x : X) (hx : p^[n] x = r) :
      count S x = count T (F n x) ∧ F (n+1) x = F n x := by
    induction n generalizing x with
    | zero =>
      change x = r at hx
      subst x
      exact ⟨root,unique _ (good r s (by rwa [fix])).2⟩
    | succ n ih =>
      obtain ⟨hc,hs⟩ := ih (p x) hx
      constructor
      · exact (good x _ hc).2
      · rw [recF (n+1),hs,recF n x]
  have inj (n : ℕ) (x z : X) (hx : p^[n] x = r) (hz : p^[n] z = r)
      (eq : F n x = F n z) : x = z := by
    induction n generalizing x z with
    | zero => exact hx.trans hz.symm
    | succ n ih =>
      have a := (stable n (p x) hx).1
      have b := (stable n (p z) hz).1
      have hq := congrArg q eq
      rw [recF,recF,(good x _ a).1,(good z _ b).1] at hq
      have hp := ih (p x) (p z) hx hz hq
      rw [recF,recF,← hp] at eq
      exact separate x z _ a hp eq
  have bij := (Fintype.bijective_iff_injective_and_card (F N)).mpr
    ⟨fun x z eq => inj N x z (nil x) (nil z) eq,size⟩
  refine ⟨Equiv.ofBijective (F N) bij,unique _ (stable N r (nil r)).1,?_,?_⟩
  · intro x
    change F N (p x) = q (F N x)
    rw [← (stable N x (nil x)).2,recF]
    exact (good x _ (stable N (p x) (nil _)).1).1.symm
  · intro x
    exact (children S T x _ (stable N x (nil x)).1).1
end TreeTests
#print axioms TreeTests.recover
