import PowerMaps.Lines

namespace MarkerColumns
open Col Multiplicative SemidirectProduct
variable {q : ℕ} [Fact q.Prime] {D E : Set (ZMod q)}
  {K : Type} [Field K]

private def perm (a c : ZMod q) (ha : a ≠ 0) : ZMod q ≃ ZMod q where
  toFun x := c + a*x
  invFun y := (y-c)/a
  left_inv x := by field_simp; ring
  right_inv y := by field_simp; ring

private def cols (l r : ZMod q ≃ ZMod q) (h : D ≃ E) : Col D ≃ Col E where
  toFun
    | X x => X (l x)
    | Y y => Y (r y)
    | Z z => Z (h z)
  invFun
    | X x => X (l.symm x)
    | Y y => Y (r.symm y)
    | Z z => Z (h.symm z)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

-- Send normals contragrediently so the character argument is unchanged.
private def dual (a c : ZMod q) (ha : a ≠ 0) : Normal q ≃* Normal q where
  toFun b := normal b.1.toAdd (b.2.1.toAdd - c*(b.2.2.toAdd/a)) (b.2.2.toAdd/a)
  invFun b := normal b.1.toAdd (b.2.1.toAdd + c*b.2.2.toAdd) (a*b.2.2.toAdd)
  left_inv b := by
    apply Prod.ext
    · rfl
    apply Prod.ext <;> apply toAdd.injective <;> simp [normal] ; field_simp
  right_inv b := by
    apply Prod.ext
    · rfl
    apply Prod.ext <;> apply toAdd.injective <;> simp [normal,ha]
  map_mul' b d := by
    apply Prod.ext
    · rfl
    apply Prod.ext <;> apply toAdd.injective <;> simp [normal] <;> ring

theorem affineToGroup {χ : ZMod q → K}
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (act : Acts χ φ) (act' : Acts χ ψ) (a c : ZMod q) (ha : a ≠ 0)
    (image : E = (fun x => c + a*x) '' D) :
    Nonempty ((Kernel D K ⋊[φ] Normal q) ≃* (Kernel E K ⋊[ψ] Normal q)) := by
  let r := perm a c ha
  have mem (x : ZMod q) : x ∈ D ↔ r x ∈ E := by
    rw [image]
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,e⟩
      exact (show y = x from r.injective e) ▸ hy
  let h : D ≃ E := r.subtypeEquiv mem
  let s := cols (perm a 0 ha) r h
  let t := dual a c ha
  have pairing (b : Normal q) (i : Col D) : dot (t b) (s i) = dot b i := by
    cases i <;> simp [s,cols,h,r,t,dual,perm,dot,normal,Equiv.subtypeEquiv] <;>
      field_simp <;> ring
  let k : Kernel D K ≃* Kernel E K :=
    ⟨s.arrowCongr (Equiv.refl _),fun _ _ => rfl⟩
  refine ⟨SemidirectProduct.congr k t ?_⟩
  intro b
  apply MulEquiv.ext
  intro u
  funext y
  apply toAdd.injective
  change (φ b u (s.symm y)).toAdd = (ψ (t b) (k u) y).toAdd
  rw [act,act',← pairing b (s.symm y),s.apply_symm_apply]
  rfl

theorem classification {p : ℕ} [CharP K p] [Fintype E]
    (hq : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (cop : p.Coprime q) {χ : ZMod q → K}
    (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (act : Acts χ φ) (act' : Acts χ ψ) :
    Nonempty (PowerIncidence.Witness (Kernel D K ⋊[φ] Normal q)
      (Kernel E K ⋊[ψ] Normal q) p q) ↔
    Nonempty ((Kernel D K ⋊[φ] Normal q) ≃* (Kernel E K ⋊[ψ] Normal q)) := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨a,c,ha,h⟩ := groupToAffine hq small d e ne cop faith act act' w
    exact affineToGroup act act' a c ha h
  · rintro ⟨f⟩
    exact ⟨⟨f.toEquiv, fun x => map_pow f x p, fun x => map_pow f x q⟩⟩
end MarkerColumns
#print axioms MarkerColumns.affineToGroup
#print axioms MarkerColumns.classification
