import PowerMaps.WitnessPair
namespace MarkerColumns
open Col
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)}

inductive Line (q : ℕ) where
  | rowX | rowY | rowZ
  | cross (i j : ZMod q)
open Line

def lineEquiv (q : ℕ) : Line q ≃ (Unit ⊕ Unit ⊕ Unit ⊕ ZMod q × ZMod q) where
  toFun
    | rowX => .inl ()
    | rowY => .inr (.inl ())
    | rowZ => .inr (.inr (.inl ()))
    | cross i j => .inr (.inr (.inr (i,j)))
  invFun
    | .inl _ => rowX
    | .inr (.inl _) => rowY
    | .inr (.inr (.inl _)) => rowZ
    | .inr (.inr (.inr z)) => cross z.1 z.2
  left_inv := by intro l; cases l <;> rfl
  right_inv := by rintro (_|_|_|_) <;> rfl

instance [NeZero q] : Fintype (Line q) := Fintype.ofEquiv _ (lineEquiv q).symm

def onLine (D : Set (ZMod q)) (l : Line q) : Set (Col D) :=
  {c | match l,c with
    | rowX,X _ | rowY,Y _ | rowZ,Z _ => True
    | cross i _,X a => a = i
    | cross _ j,Y b => b = j
    | cross i j,Z d => d.val = j-i
    | _,_ => False}

def through : Col D → Col D → Line q
  | X _,X _ => rowX
  | Y _,Y _ => rowY
  | Z _,Z _ => rowZ
  | X i,Y j | Y j,X i => cross i j
  | X i,Z d | Z d,X i => cross i (d.val+i)
  | Y j,Z d | Z d,Y j => cross (j-d.val) j

theorem throughEq (l : Line q) (c d : Col D) (ne : c ≠ d)
    (a : c ∈ onLine D l) (b : d ∈ onLine D l) : through c d = l := by
  cases l <;> cases c <;> cases d <;> simp [onLine,through] at a b ne ⊢ <;>
    first | contradiction | exact False.elim (ne (a.trans b.symm)) |
      exact False.elim (ne (Subtype.ext (a.trans b.symm))) |
      simp [a,b,add_comm]

theorem two (u v : D) (ne : u ≠ v) (l : Line q) :
    ∃ c d : Col D, c ≠ d ∧ c ∈ onLine D l ∧ d ∈ onLine D l := by
  cases l with
  | rowX => exact ⟨X 0,X 1,by simp,by trivial,by trivial⟩
  | rowY => exact ⟨Y 0,Y 1,by simp,by trivial,by trivial⟩
  | rowZ => exact ⟨Z u,Z v,by simpa,by trivial,by trivial⟩
  | cross i j => exact ⟨X i,Y j,by simp,rfl,rfl⟩

theorem lineInj (u v : D) (ne : u ≠ v) : Function.Injective (onLine D) := by
  intro l m h
  obtain ⟨c,d,n,a,b⟩ := two u v ne l
  exact (throughEq l c d n a b).symm.trans
    (throughEq m c d n (h ▸ a) (h ▸ b))

def rep (l : Line q) (u : ZMod q) : Normal q := match l with
  | rowX => normal 0 u 0
  | rowY => normal u 0 0
  | rowZ => normal u u 0
  | cross i j => normal (-i*u) (-j*u) u

theorem repInj (l : Line q) : Function.Injective (rep l) := by
  intro u v h
  cases l <;> simp [rep,normal] at h <;> tauto

theorem repNe (l : Line q) {u : ZMod q} (h : u ≠ 0) : rep l u ≠ 1 :=
  fun e => h (repInj l (e.trans (by cases l <;> simp [rep,normal] <;> rfl)))

theorem repOn (l : Line q) {u : ZMod q} (h : u ≠ 0) (c : Col D) :
    dot (rep l u) c = 0 ↔ c ∈ onLine D l := by
  cases l <;> cases c <;> simp [rep,dot,normal,onLine,h]
  all_goals
    constructor
    · intro e
      apply mul_right_cancel₀ h
      linear_combination e
    · intro e
      rw [e]; ring

theorem classify (b : Normal q) (hb : b ≠ 1) (c : Col D) (hc : dot b c = 0) :
    ∃ l u, u ≠ 0 ∧ b = rep l u := by
  obtain ⟨x,y,z⟩ := b
  let a := x.toAdd
  let t := y.toAdd
  let w := z.toAdd
  change normal a t w ≠ 1 at hb
  change dot (normal a t w) c = 0 at hc
  change ∃ l u, u ≠ 0 ∧ normal a t w = rep l u
  by_cases h : w = 0
  · rw [h] at hc hb ⊢
    by_cases ha : a = 0
    · rw [ha] at hb ⊢
      exact ⟨rowX,t,fun e => hb (by rw [e]; rfl),rfl⟩
    by_cases ht : t = 0
    · exact ⟨rowY,a,ha,by rw [ht]; rfl⟩
    have eq : t = a := by
      cases c <;> simp [dot,normal,ha,ht] at hc
      linear_combination hc
    exact ⟨rowZ,a,ha,by rw [eq]; rfl⟩
  · refine ⟨cross (-(a/w)) (-(t/w)),w,h,?_⟩
    simp [rep,div_mul_cancel₀ _ h]

end MarkerColumns
