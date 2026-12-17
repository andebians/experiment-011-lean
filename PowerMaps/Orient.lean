import PowerMaps.RowCount
import PowerMaps.AffineIso
namespace MarkerColumns
open Col Multiplicative RowCount
variable {q : ℕ} [Fact q.Prime] {D E : Set (ZMod q)}

def swapCol : Col E ≃ Col E :=
  let s : Col E → Col E
    | X i => Y (-i)
    | Y i => X (-i)
    | Z d => Z d
  have h : Function.Involutive s := by intro x; cases x <;> simp [s]
  ⟨s,s,h,h⟩

def swapNormal : Normal q ≃* Normal q :=
  let s (b : Normal q) := normal b.2.1.toAdd b.1.toAdd (-b.2.2.toAdd)
  have h : Function.Involutive s := by intro x; simp [s,normal]
  { toFun := s, invFun := s, left_inv := h, right_inv := h
    map_mul' := by intros; simp [s,normal,mul_comm] }

theorem swapDot (c : Col E) (b : Normal q) : dot (swapNormal b) (swapCol c) = 0 ↔ dot b c = 0 := by
  cases c <;> simp [swapNormal,swapCol,dot,normal]
  constructor <;> intro h <;> linear_combination -h

def straight (r : Rows D E) : Col D ≃ Col E where
  toFun
    | X i => X (r.val.1 i)
    | Y i => Y (r.val.2.1 i)
    | Z i => Z (r.val.2.2 i)
  invFun
    | X i => X (r.val.1.symm i)
    | Y i => Y (r.val.2.1.symm i)
    | Z i => Z (r.val.2.2.symm i)
  left_inv := by intro c; cases c <;> simp
  right_inv := by intro c; cases c <;> simp

def orient (z : Bool × Rows D E) : Col D ≃ Col E :=
  if z.1 then (straight z.2).trans swapCol else straight z.2

theorem orientInj : Function.Injective (orient (D := D) (E := E)) := by
  have inj : Function.Injective (straight (D := D) (E := E)) := by
    intro r s e
    exact Subtype.ext (Prod.ext (Equiv.ext fun i => Col.X.inj (Equiv.congr_fun e (X i)))
      (Prod.ext (Equiv.ext fun j => Col.Y.inj (Equiv.congr_fun e (Y j)))
        (Equiv.ext fun d => Col.Z.inj (Equiv.congr_fun e (Z d)))))
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he := Equiv.congr_fun h (X 0)
  cases a <;> cases b
  · exact Prod.ext rfl (inj h)
  · simp [orient,straight,swapCol] at he
  · simp [orient,straight,swapCol] at he
  · exact Prod.ext rfl (inj (Equiv.ext fun i => swapCol.injective (Equiv.congr_fun h i)))

private theorem normalForm (f : Col D ≃ Col E) (hf : Lines f)
    (a : ∀ i, ∃ j, f (X i) = X j) (b : ∀ i, ∃ j, f (Y i) = Y j)
    (m : ∀ c, (∃ d, c = Z d) ↔ ∃ d, f c = Z d) :
    ∃ r : Rows D E, straight r = f := by
  choose u hu using a
  choose v hv using b
  choose k hk using fun d : D => (m (Z d)).mp ⟨d,rfl⟩
  have iu : Function.Injective u := fun i j e => X.inj (f.injective (by rw [hu,hu,e]))
  have iv : Function.Injective v := fun i j e => Y.inj (f.injective (by rw [hv,hv,e]))
  have ik : Function.Injective k := fun i j e => Z.inj (f.injective (by rw [hk,hk,e]))
  have sk : Function.Surjective k := by
    intro d
    obtain ⟨c,h⟩ := f.surjective (Z d)
    obtain ⟨x,rfl⟩ := (m c).mpr ⟨d,h⟩
    exact ⟨x,Z.inj ((hk x).symm.trans h)⟩
  have eq (i : ZMod q) (d : D) : v (i+d.val) = u i + (k d).val := by
    obtain ⟨t,nt,h⟩ := hf (normal (-i) (-(i+d.val)) 1)
      (by intro e; have := congrArg (fun b : Normal q => b.2.2.toAdd) e; simp [normal] at this)
    apply triple nt
    · rw [← hu,← h]; simp [dot,normal]
    · rw [← hv,← h]; simp [dot,normal]
    · rw [← hk,← h]; simp [dot,normal]
  refine ⟨⟨(Equiv.ofBijective u ⟨iu,Finite.surjective_of_injective iu⟩,
    Equiv.ofBijective v ⟨iv,Finite.surjective_of_injective iv⟩,Equiv.ofBijective k ⟨ik,sk⟩),eq⟩,?_⟩
  apply Equiv.ext
  intro c
  cases c with
  | X i => exact (hu i).symm
  | Y j => exact (hv j).symm
  | Z d => exact (hk d).symm

theorem orientSur [Fintype E] (hq : 3 < q) (small : Fintype.card E < q)
    (f : Col D ≃ Col E) (hf : Lines f) : ∃ z, orient z = f := by
  obtain ⟨s,m⟩ := rows hq small f hf
  rcases s with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨r,e⟩ := normalForm f hf a b m
    exact ⟨(false,r),e⟩
  · have lines : Lines (f.trans swapCol) := by
      intro x hx
      obtain ⟨y,hy,h⟩ := hf x hx
      exact ⟨swapNormal y,fun e => hy (swapNormal.injective (e.trans (map_one _).symm)),
        fun c => (h c).trans (swapDot _ _).symm⟩
    obtain ⟨r,e⟩ := normalForm (f.trans swapCol) lines
      (fun i => by obtain ⟨j,h⟩ := a i; exact ⟨-j,by rw [Equiv.trans_apply,h]; rfl⟩)
      (fun i => by obtain ⟨j,h⟩ := b i; exact ⟨-j,by rw [Equiv.trans_apply,h]; rfl⟩)
      (fun c => by rw [m,Equiv.trans_apply]; cases f c <;> simp [swapCol])
    refine ⟨(true,r),?_⟩
    change (straight r).trans swapCol = f
    rw [e]
    ext c
    simp only [Equiv.trans_apply]
    cases f c <;> simp [swapCol]
end MarkerColumns
#print axioms MarkerColumns.orientSur
namespace MarkerColumns
open Col Multiplicative RowCount
variable {q : ℕ} [Fact q.Prime] {D E : Set (ZMod q)}

private def shiftDual (a b c : ZMod q) (ha : a ≠ 0) : Normal q ≃* Normal q where
  toFun t := normal (t.1.toAdd - b*(t.2.2.toAdd/a))
    (t.2.1.toAdd - c*(t.2.2.toAdd/a)) (t.2.2.toAdd/a)
  invFun t := normal (t.1.toAdd + b*t.2.2.toAdd)
    (t.2.1.toAdd + c*t.2.2.toAdd) (a*t.2.2.toAdd)
  left_inv t := by simp [normal,mul_div_cancel₀ _ ha]
  right_inv t := by simp [normal,ha]
  map_mul' t u := by
    apply Prod.ext
    · apply toAdd.injective; simp [normal]; ring
    apply Prod.ext <;> apply toAdd.injective <;> simp [normal] <;> ring

theorem dualRows (d e : D) (ne : d ≠ e) (z : Bool × Rows D E) :
    ∃ t : Normal q ≃* Normal q, ∀ b c, dot b c = 0 ↔ dot (t b) (orient z c) = 0 := by
  obtain ⟨o,r⟩ := z
  obtain ⟨⟨b,⟨⟨a,c⟩,ha,im⟩⟩,rfl⟩ := (RowCount.bijective d e ne).2 r
  let t := shiftDual a (b-c) b ha
  let l := straight (RowCount.build (D := D) (E := E) (b,⟨(a,c),ha,im⟩))
  have h (u : Normal q) (x : Col D) : dot (t u) (l x) = dot u x := by
    let w := u.2.2.toAdd/a
    cases x with
    | X i =>
      change u.1.toAdd - (b-c)*w + (b-c+a*i)*w = u.1.toAdd+i*u.2.2.toAdd
      unfold w; field_simp; ring
    | Y i =>
      change u.2.1.toAdd - b*w + (b+a*i)*w = u.2.1.toAdd+i*u.2.2.toAdd
      unfold w; field_simp; ring
    | Z i =>
      change -(u.1.toAdd-(b-c)*w)+(u.2.1.toAdd-b*w)+(c+a*i.val)*w =
        -u.1.toAdd+u.2.1.toAdd+i.val*u.2.2.toAdd
      unfold w; field_simp; ring
  cases o
  · exact ⟨t,fun u x => by change _ ↔ dot (t u) (l x) = 0; rw [h]⟩
  · refine ⟨t.trans swapNormal,fun u x => ?_⟩
    change _ ↔ dot (swapNormal (t u)) (swapCol (l x)) = 0
    rw [swapDot,h]
end MarkerColumns
#print axioms MarkerColumns.dualRows
