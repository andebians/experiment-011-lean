import PowerMaps.PrimeMarkers
namespace RowCount
variable {q : ℕ} [Fact q.Prime] {D E : Set (ZMod q)}

abbrev Transport (D E : Set (ZMod q)) :=
  {ac : ZMod q × ZMod q // ac.1 ≠ 0 ∧ E = (fun x => ac.2 + ac.1*x) '' D}

-- After normalizing orientation by (X i, Y j, Z d) ↦ (Y (-i), X (-j), Z d).
abbrev Rows (D E : Set (ZMod q)) :=
  {r : Equiv.Perm (ZMod q) × Equiv.Perm (ZMod q) × (D ≃ E) //
    ∀ i (d : D), r.2.1 (i+d.val) = r.1 i + (r.2.2 d).val}

private def perm (a b : ZMod q) (h : a ≠ 0) : Equiv.Perm (ZMod q) where
  toFun x := b+a*x
  invFun y := (y-b)/a
  left_inv x := by simp [h]
  right_inv y := by dsimp; rw [mul_div_cancel₀ _ h]; abel

private def markers (t : Transport D E) : D ≃ E :=
  (perm t.val.1 t.val.2 t.property.1).subtypeEquiv (fun x => by
    change x ∈ D ↔ perm t.val.1 t.val.2 t.property.1 x ∈ E
    refine Iff.trans ?_ (Set.ext_iff.mp t.property.2.symm _)
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨y,hy,h⟩
      have e : y = x := (perm t.val.1 t.val.2 t.property.1).injective h
      exact e ▸ hy)

def build (z : ZMod q × Transport D E) : Rows D E :=
  ⟨(perm z.2.val.1 (z.1-z.2.val.2) z.2.property.1,
    perm z.2.val.1 z.1 z.2.property.1,markers z.2),fun i d => by
      change z.1+z.2.val.1*(i+d.val) = z.1-z.2.val.2+z.2.val.1*i+(z.2.val.2+z.2.val.1*d.val)
      ring⟩

theorem bijective (d e : D) (ne : d ≠ e) :
    Function.Bijective (build (D := D) (E := E)) := by
  classical
  constructor
  · rintro ⟨b,⟨⟨a,c⟩,h⟩⟩ ⟨v,⟨⟨u,w⟩,k⟩⟩ eq
    have g (i : ZMod q) : b+a*i = v+u*i := congrArg (fun t : Rows D E => t.val.2.1 i) eq
    have f : b-c+a*0 = v-w+u*0 := congrArg (fun t : Rows D E => t.val.1 0) eq
    have bv : b = v := by simpa using g 0
    subst v
    have au : a = u := by simpa using g 1
    subst u
    have cw : c = w := by simpa using f
    subst w
    rfl
  · rintro ⟨⟨f,g,h⟩,ok⟩
    let k (x : ZMod q) := if hx : x ∈ D then (h ⟨x,hx⟩).val else 0
    have ke (x : D) : k x.val = (h x).val := by simp [k,x.property]
    have line (i x : ZMod q) (hx : x ∈ D) : g (i+x) = f i + k x := by
      simpa [k,hx] using ok i ⟨x,hx⟩
    have diff : k d.val ≠ k e.val := by
      rw [ke,ke]
      exact fun z => ne (h.injective (Subtype.ext z))
    obtain ⟨a,c,ha,hg,hf,hk⟩ := MarkerRigidity.affinePrime D f g k line d.val e.val
      d.property e.property (fun z => ne (Subtype.ext z)) diff
    have val (x : D) : (h x).val = c+a*x.val := (ke x).symm.trans (hk x.val x.property)
    have img : E = (fun x => c+a*x) '' D := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx⟩ := h.surjective ⟨y,hy⟩
        exact ⟨x.val,x.property,(val x).symm.trans (congrArg Subtype.val hx)⟩
      · rintro ⟨x,hx,rfl⟩
        exact Eq.mp (congrArg (fun z => z ∈ E) (val ⟨x,hx⟩)) (h ⟨x,hx⟩).property
    refine ⟨(g 0,⟨(a,c),ha,img⟩),Subtype.ext (Prod.ext (Equiv.ext fun i => (hf i).symm)
      (Prod.ext (Equiv.ext fun i => (hg i).symm) (Equiv.ext fun x => Subtype.ext (val x).symm)))⟩

theorem count (d e : D) (ne : d ≠ e) :
    Nat.card (Bool × Rows D E) = 2*q*Nat.card (Transport D E) := by
  rw [Nat.card_prod,← Nat.card_congr (Equiv.ofBijective build (bijective d e ne)),Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := ZMod q),ZMod.card,mul_assoc]
end RowCount
#print axioms RowCount.count
