import PowerMaps.Extend
namespace TreeTests
open Test
open scoped Classical
variable {G H A : Type} [Fintype A] [Fintype G] [Fintype H]
  [CommGroup G] [CommGroup H] [DecidableEq G] [DecidableEq H]

def shape : Test (Set A) → Test Unit
  | unit => unit
  | mark _ => mark ()
  | join u v => join (shape u) (shape v)
  | branch u => branch (shape u)

noncomputable def contains (n : ℕ) (c : G → Set A) (x : G) : Test (Set A) → ℤ
  | unit => 1
  | mark s => if s ⊆ c x then 1 else 0
  | join u v => contains n c x u * contains n c x v
  | branch u => ∑ y, if y^n = x then contains n c y u else 0

def AdditiveTest (P : (G → ℤ) → (H → ℤ) → Prop) :=
  P 0 0 ∧ ∀ f g u v, P f g → P u v → P (f-u) (g-v)

omit [CommGroup G] [CommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
private theorem sumTest {P : (G → ℤ) → (H → ℤ) → Prop} (hp : AdditiveTest P)
    {I : Type} (s : Finset I) (f : I → G → ℤ) (g : I → H → ℤ)
    (ok : ∀ i ∈ s, P (f i) (g i)) : P (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    simpa using hp.2 _ _ _ _ (ok a (by simp))
      (hp.2 _ _ _ _ hp.1 (ih (fun i h => ok i (by simp [h]))))

omit [CommGroup G] [CommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
private theorem exactMark {P : (G → ℤ) → (H → ℤ) → Prop} (hp : AdditiveTest P)
    (c : G → Set A) (d : H → Set A)
    (ok : ∀ s : Set A, P (fun x => if s ⊆ c x then 1 else 0)
      (fun y => if s ⊆ d y then 1 else 0)) (s : Set A) :
    P (fun x => if c x = s then 1 else 0) (fun y => if d y = s then 1 else 0) := by
  classical
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    let U := Finset.univ.filter (fun z : Set A => s ⊂ z)
    have split {X : Type} (e : X → Set A) :
        (fun x => if e x = s then (1 : ℤ) else 0) =
        (fun x => if s ⊆ e x then (1 : ℤ) else 0) -
        ∑ z ∈ U, (fun x => if e x = z then (1 : ℤ) else 0) := by
      funext x
      simp only [Pi.sub_apply,Finset.sum_apply,Finset.sum_ite_eq, U, Finset.mem_filter,
        Finset.mem_univ,true_and,Set.ssubset_iff_subset_ne]
      by_cases h : e x = s
      · simp [h]
      · simp [h,Ne.symm h]
    rw [split c,split d]
    exact hp.2 _ _ _ _ (ok s) (sumTest hp U _ _ (fun z hz => ih z (Finset.mem_filter.mp hz).2))

private theorem convertTest (n : ℕ) (c : G → Set A) (d : H → Set A) (t : Test (Set A))
    (P : (G → ℤ) → (H → ℤ) → Prop) (hp : AdditiveTest P)
    (ok : ∀ u : Test (Set A), shape u = shape t →
      P (fun x => contains n c x u) (fun y => contains n d y u)) :
    P (fun x => count (primary c n) x t) (fun y => count (primary d n) y t) := by
  induction t generalizing P with
  | unit => simpa [count,contains] using ok unit rfl
  | mark s =>
    simp only [count,primary]
    apply exactMark hp c d
    intro z
    simpa only [contains] using ok (mark z) rfl
  | join a b ia ib =>
    simp only [count]
    apply ia (fun f g => P (fun x => f x * count (primary c n) x b)
      (fun y => g y * count (primary d n) y b))
    · constructor
      · simp; exact hp.1
      · intro f g u v h k
        simpa only [Pi.sub_apply,sub_mul,Pi.sub_def] using hp.2 _ _ _ _ h k
    intro i hi
    apply ib (fun f g => P (fun x => contains n c x i * f x)
      (fun y => contains n d y i * g y))
    · constructor
      · simp; exact hp.1
      · intro f g u v h k
        simpa only [Pi.sub_apply,mul_sub,Pi.sub_def] using hp.2 _ _ _ _ h k
    intro j hj
    simpa only [contains] using ok (join i j) (by simp [shape,hi,hj])
  | branch a ih =>
    let lift {X : Type} [CommGroup X] [Fintype X] [DecidableEq X] (f : X → ℤ) (x : X) :=
      ∑ y, if y^n = x then f y else 0
    have zero {X : Type} [CommGroup X] [Fintype X] [DecidableEq X] : lift (0 : X → ℤ) = 0 :=
      by funext x; simp [lift]
    have sub {X : Type} [CommGroup X] [Fintype X] [DecidableEq X] (f g : X → ℤ) :
        lift (f-g) = lift f - lift g := by
      funext x
      simp only [lift,Pi.sub_apply,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      split <;> simp
    have value {X : Type} [CommGroup X] [Fintype X] [DecidableEq X] (e : X → Set A) :
        (fun x => count (primary e n) x (branch a)) = lift (fun x => count (primary e n) x a) := by
      funext x
      rw [branchSum]; simp [primary,Finset.sum_filter,lift]
    rw [value,value]
    apply ih (fun f g => P (lift f) (lift g))
    · exact ⟨by dsimp only; rw [zero,zero]; exact hp.1,fun f g u v h k => by dsimp only; rw [sub,sub]; exact hp.2 _ _ _ _ h k⟩
    intro i hi
    simpa only [contains,lift] using ok (branch i) (by simp [shape,hi])

theorem exactCounts (n : ℕ) (c : G → Set A) (d : H → Set A) (t : Test (Set A))
    (tests : ∀ u : Test (Set A), shape u = shape t → contains n c 1 u = contains n d 1 u) :
    count (primary c n) 1 t = count (primary d n) 1 t :=
  convertTest n c d t (fun f g => f 1 = g 1)
    ⟨rfl,fun _ _ _ _ h k => congrArg₂ (· - ·) h k⟩ tests
end TreeTests
#print axioms TreeTests.exactCounts
