import PowerMaps.MarkerColumns
import PowerMaps.PrimeMarkers
namespace MarkerColumns
open Col Multiplicative
variable {q : ℕ} [Fact q.Prime] {D E : Set (ZMod q)}

def Lines (f : Col D ≃ Col E) := ∀ b : Normal q, b ≠ 1 →
  ∃ t : Normal q, t ≠ 1 ∧ ∀ c, dot b c = 0 ↔ dot t (f c) = 0

private theorem long (hq : 3 < q) [Fintype E] (small : Fintype.card E < q)
    (t : Normal q) (nt : t ≠ 1) (g : ZMod q → Col E) (inj : Function.Injective g)
    (kill : ∀ i, dot t (g i) = 0) :
    (∀ c : Col E, dot t c = 0 ↔ ∃ i, c = X i) ∨
    (∀ c : Col E, dot t c = 0 ↔ ∃ i, c = Y i) := by
  obtain ⟨a,b,z⟩ := t
  change (a,b,z) ≠ 1 at nt
  by_cases hz : z.toAdd = 0
  · by_cases ha : a.toAdd = 0
    · have hb : b.toAdd ≠ 0 := by
        intro h
        exact nt (Prod.ext (toAdd.injective ha) (Prod.ext (toAdd.injective h) (toAdd.injective hz)))
      left; intro c; cases c <;> simp [dot,ha,hz,hb]
    by_cases hb : b.toAdd = 0
    · right; intro c; cases c <;> simp [dot,hb,hz,ha]
    have only (i : ZMod q) : ∃ d : E, g i = Z d := by
      have h := kill i
      cases e : g i with
      | X j => simp [e,dot,hz,ha] at h
      | Y j => simp [e,dot,hz,hb] at h
      | Z d => exact ⟨d,rfl⟩
    choose d hd using only
    have hi : Function.Injective d := fun i j e => inj (by rw [hd,hd,e])
    have := Fintype.card_le_of_injective d hi
    rw [ZMod.card] at this
    omega
  · let row : Col E → Fin 3 := fun c => match c with
      | X _ => 0
      | Y _ => 1
      | Z _ => 2
    have hi : Function.Injective (row ∘ g) := by
      intro i j h
      apply inj
      have u := kill i
      have v := kill j
      change row (g i) = row (g j) at h
      generalize g i = c at h u ⊢
      generalize g j = d at h v ⊢
      cases c <;> cases d <;> simp [row,dot] at h u v ⊢
      · exact mul_right_cancel₀ hz (add_left_cancel (u.trans v.symm))
      · exact mul_right_cancel₀ hz (add_left_cancel (u.trans v.symm))
      · exact Subtype.ext (mul_right_cancel₀ hz (add_left_cancel (u.trans v.symm)))
    have := Fintype.card_le_of_injective _ hi
    rw [ZMod.card,Fintype.card_fin] at this
    omega

theorem rows (hq : 3 < q) [Fintype E] (small : Fintype.card E < q)
    (f : Col D ≃ Col E) (hf : Lines f) :
    ((∀ i, ∃ j, f (X i) = X j) ∧ (∀ i, ∃ j, f (Y i) = Y j) ∨
     (∀ i, ∃ j, f (X i) = Y j) ∧ (∀ i, ∃ j, f (Y i) = X j)) ∧
    ∀ c, (∃ d, c = Z d) ↔ ∃ d, f c = Z d := by
  obtain ⟨s,ns,hs⟩ := hf (normal 0 1 0) (by intro e; have := congrArg (fun x : Normal q => x.2.1.toAdd) e; simp [normal] at this)
  obtain ⟨t,nt,ht⟩ := hf (normal 1 0 0) (by intro e; have := congrArg (fun x : Normal q => x.1.toAdd) e; simp [normal] at this)
  have a := long hq small s ns (fun i => f (X i))
    (fun _ _ h => Col.X.inj (f.injective h)) (fun i => (hs _).mp (by simp [dot,normal]))
  have b := long hq small t nt (fun i => f (Y i))
    (fun _ _ h => Col.Y.inj (f.injective h)) (fun i => (ht _).mp (by simp [dot,normal]))
  have ax (c : Col D) : (∃ i, c = X i) ↔ dot s (f c) = 0 := by
    rw [← hs]; cases c <;> simp [dot,normal]
  have ay (c : Col D) : (∃ i, c = Y i) ↔ dot t (f c) = 0 := by
    rw [← ht]; cases c <;> simp [dot,normal]
  have neither {S : Set (ZMod q)} (c : Col S) :
      (∃ d, c = Z d) ↔ ¬ (∃ i, c = X i) ∧ ¬ (∃ i, c = Y i) := by cases c <;> simp
  rcases a with a|a <;> rcases b with b|b
  · have h := (ay (X 0)).mpr ((b _).mpr ((a _).mp ((ax _).mp ⟨0,rfl⟩)))
    simp at h
  · refine ⟨Or.inl ⟨fun i => (a _).mp ((ax _).mp ⟨i,rfl⟩),fun i => (b _).mp ((ay _).mp ⟨i,rfl⟩)⟩,?_⟩
    intro c; rw [neither,neither,ax,ay,a,b]
  · refine ⟨Or.inr ⟨fun i => (a _).mp ((ax _).mp ⟨i,rfl⟩),fun i => (b _).mp ((ay _).mp ⟨i,rfl⟩)⟩,?_⟩
    intro c; rw [neither,neither,ax,ay,a,b,and_comm]
  · have h := (ay (X 0)).mpr ((b _).mpr ((a _).mp ((ax _).mp ⟨0,rfl⟩)))
    simp at h

theorem triple {t : Normal q} (nt : t ≠ 1) (i j : ZMod q) (d : E)
    (hx : dot t (X i : Col E) = 0) (hy : dot t (Y j : Col E) = 0)
    (hz : dot t (Z d) = 0) : j = i + d.val := by
  simp only [dot] at hx hy hz
  have nz : t.2.2.toAdd ≠ 0 := by
    intro h
    simp [h] at hx hy
    exact nt (Prod.ext (toAdd.injective hx) (Prod.ext (toAdd.injective hy) (toAdd.injective h)))
  apply mul_right_cancel₀ nz
  linear_combination hy - hx - hz

theorem affineImage (hq : 3 < q) [Fintype E] (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (f : Col D ≃ Col E) (hf : Lines f) :
    ∃ a c : ZMod q, a ≠ 0 ∧ E = (fun x => c + a*x) '' D := by
  classical
  obtain ⟨side,marks⟩ := rows hq small f hf
  choose h hh using fun x : D => (marks (Z x)).mp ⟨x,rfl⟩
  have hi : Function.Injective h := by
    intro x y z
    exact Col.Z.inj (f.injective (by rw [hh,hh,z]))
  have hs : Function.Surjective h := by
    intro y
    obtain ⟨c,hc⟩ := f.surjective (Z y)
    obtain ⟨x,rfl⟩ := (marks c).mpr ⟨y,hc⟩
    exact ⟨x,Col.Z.inj ((hh x).symm.trans hc)⟩
  let H (x : ZMod q) := if hx : x ∈ D then (h ⟨x,hx⟩).val else 0
  have he (x : D) : H x.val = (h x).val := by simp [H,x.property]
  have sec (i : ZMod q) (x : D) :
      ∃ t : Normal q, t ≠ 1 ∧ dot t (f (X i)) = 0 ∧
        dot t (f (Y (i+x.val))) = 0 ∧ dot t (Z (h x)) = 0 := by
    obtain ⟨t,nt,k⟩ := hf (normal (-i) (-(i+x.val)) 1) (by
      intro z; have := congrArg (fun b : Normal q => b.2.2.toAdd) z; simp [normal] at this)
    refine ⟨t,nt,(k _).mp (by simp [dot,normal]),(k _).mp (by simp [dot,normal]),?_⟩
    rw [← hh]; apply (k _).mp; simp [dot,normal]
  have matching : ∃ F G : ZMod q → ZMod q, ∀ i x, x ∈ D → G (i+x) = F i + H x := by
    rcases side with ⟨xx,yy⟩|⟨xy,yx⟩
    · choose F hF using xx
      choose G hG using yy
      refine ⟨F,G,?_⟩
      intro i x hx
      obtain ⟨t,nt,s,u,v⟩ := sec i ⟨x,hx⟩
      rw [hF] at s
      rw [hG] at u
      rw [show H x = (h ⟨x,hx⟩).val from he ⟨x,hx⟩]
      exact triple nt _ _ _ s u v
    · choose F hF using xy
      choose G hG using yx
      refine ⟨fun i => -F i,fun j => -G j,?_⟩
      intro i x hx
      obtain ⟨t,nt,s,u,v⟩ := sec i ⟨x,hx⟩
      rw [hF] at s
      rw [hG] at u
      rw [show H x = (h ⟨x,hx⟩).val from he ⟨x,hx⟩]
      have k : F i = G (i+x) + (h ⟨x,hx⟩).val := triple nt _ _ _ u s v
      dsimp only; rw [k]; ring
  obtain ⟨F,G,hfg⟩ := matching
  obtain ⟨a,c,ha,_,_,line⟩ := MarkerRigidity.affinePrime (fun x => x ∈ D) F G H hfg
    d.val e.val d.property e.property (fun k => ne (Subtype.ext k))
    (by rw [he,he]; exact fun k => ne (hi (Subtype.ext k)))
  have form (x : D) : (h x).val = c + a*x.val := (he x).symm.trans (line x.val x.property)
  refine ⟨a,c,ha,Set.ext ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := hs ⟨y,hy⟩
    exact ⟨x.val,x.property,(form x).symm.trans (congrArg Subtype.val hx)⟩
  · rintro ⟨x,hx,rfl⟩
    change c + a*x ∈ E
    exact (show (h ⟨x,hx⟩).val = c + a*x from form ⟨x,hx⟩) ▸ (h ⟨x,hx⟩).property
end MarkerColumns
#print axioms MarkerColumns.affineImage

namespace MarkerColumns
open SemidirectProduct
theorem groupToAffine {q p : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K p]
    {D E : Set (ZMod q)} [Fintype E] (hq : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (cop : p.Coprime q) {χ : ZMod q → K}
    (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (a : Acts χ φ) (a' : Acts χ ψ)
    (w : PowerIncidence.Witness (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) p q) :
    ∃ m c : ZMod q, m ≠ 0 ∧ E = (fun x => c + m*x) '' D := by
  obtain ⟨f,hf⟩ := reduce cop faith a a' w
  exact affineImage hq small d e ne f hf
end MarkerColumns
#print axioms MarkerColumns.groupToAffine
