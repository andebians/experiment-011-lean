import Std

namespace MarkerRigidity

-- Only the field laws needed for the two-marker translation argument.
structure Laws (F : Type) [Zero F] [Add F] [Sub F] [Mul F] : Prop where
  add_zero : ∀ x : F, x + 0 = x
  zero_add : ∀ x : F, 0 + x = x
  assoc : ∀ x y z : F, x + y + z = x + (y + z)
  add_sub : ∀ x y z : F, x + y - z = x + (y - z)
  sub_add : ∀ x y z : F, x - y + z = x + (z - y)
  cancel : ∀ x y : F, (x+y)-x = y
  undo : ∀ x y : F, x - y + y = x
  distribute : ∀ a x y : F, a * (x + y) = a * x + a * y
  mul_zero : ∀ a : F, a * 0 = 0
  zero_mul : ∀ a : F, 0 * a = 0
  sub_ne : ∀ x y : F, x ≠ y → x - y ≠ 0
  solve : ∀ u v : F, u ≠ 0 → ∃ a : F, a * u = v
  cyclic : ∀ u : F, u ≠ 0 → ∀ P : F → Prop, P 0 →
    (∀ x, P x → P (x + u)) → ∀ x, P x

variable {F : Type} [Zero F] [Add F] [Sub F] [Mul F]

theorem affine (L : Laws F) (D : F → Prop) (f g h : F → F)
    (matching : ∀ i d, D d → g (i + d) = f i + h d)
    (d e : F) (hd : D d) (he : D e) (hne : d ≠ e) (himage : h d ≠ h e) :
    ∃ a c : F, a ≠ 0 ∧ (∀ x, g x = g 0 + a*x) ∧
      ∀ x, D x → h x = c + a*x := by
  have step (x : F) : g (x + (d-e)) = g x + (h d - h e) := by
    have base := matching (x-e) e he
    rw [L.undo] at base
    rw [← L.sub_add, matching _ _ hd, base, L.assoc]
    have cancel : h e + (h d - h e) = h d := by
      rw [← L.add_sub, L.cancel]
    rw [cancel]
  obtain ⟨a,ha⟩ := L.solve (d-e) (h d-h e) (L.sub_ne _ _ hne)
  have nz : a ≠ 0 := by
    intro hz
    rw [hz, L.zero_mul] at ha
    exact L.sub_ne _ _ himage ha.symm
  have line : ∀ x : F, g x = g 0 + a*x := by
    apply L.cyclic (d-e) (L.sub_ne _ _ hne)
    · rw [L.mul_zero, L.add_zero]
    · intro x hx
      rw [step, hx, L.distribute, ha, L.assoc]
  refine ⟨a, g 0 - f 0, nz, line, ?_⟩
  intro x hx
  have h0 := matching 0 x hx
  rw [L.zero_add] at h0
  calc
    h x = (f 0 + h x) - f 0 := (L.cancel _ _).symm
    _ = (g 0 + a*x) - f 0 := by rw [← h0, line x]
    _ = (g 0 - f 0) + a*x := by rw [L.add_sub, L.sub_add]

-- Test the concrete affine obstruction without assuming the matching equations.
def inE (x : Fin 7) : Bool := x == 0 || x == 1 || x == 3

theorem seven : ∀ a c : Fin 7, a ≠ 0 →
    ¬ (inE c ∧ inE (c+a) ∧ inE (c+a+a)) := by decide

private def walk (u : Fin 7) : Nat → Fin 7
  | 0 => 0
  | n+1 => walk u n + u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lawsSeven : Laws (Fin 7) := by
  constructor
  all_goals try decide
  intro u hn P start step x
  have reach : ∀ v : Fin 7, v ≠ 0 → ∀ y : Fin 7,
      ∃ n : Fin 7, walk v n.val = y := by decide
  obtain ⟨n, rfl⟩ := reach u hn x
  suffices ∀ k : Nat, P (walk u k) from this n.val
  intro k
  induction k with
  | zero => exact start
  | succ k ih => exact step _ ih

-- No solution even if the three functions are not assumed bijective.
theorem noMatchingSeven (f g h : Fin 7 → Fin 7)
    (matching : ∀ i d, (d = 0 ∨ d = 1 ∨ d = 2) → g (i + d) = f i + h d)
    (distinct : h 1 ≠ h 0)
    (images : inE (h 0) ∧ inE (h 1) ∧ inE (h 2)) : False := by
  obtain ⟨a,c,hn,_,line⟩ :=
    affine lawsSeven (fun d => d = 0 ∨ d = 1 ∨ d = 2) f g h matching 1 0
      (by decide) (by decide) (by decide) distinct
  rw [line 0 (by decide), line 1 (by decide), line 2 (by decide)] at images
  have simp7 : ∀ b z : Fin 7, z + b*0 = z ∧ z + b*1 = z+b ∧
      z + b*2 = z+b+b := by decide
  have ⟨h0,h1,h2⟩ := simp7 a c
  rw [h0,h1,h2] at images
  exact seven a c hn images

end MarkerRigidity
