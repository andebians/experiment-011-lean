import Mathlib
namespace OrbitCounts

-- Free action with orbit labels I and coordinates in H.
variable {I H : Type} [Group H]
abbrev Maps (I H : Type) [Group H] :=
  {f : Equiv.Perm (I × H) // ∀ i x h, f (i, x*h) = ((f (i,x)).1, (f (i,x)).2*h)}

def assemble (z : Equiv.Perm I × (I → H)) : Maps I H :=
  ⟨⟨fun t => (z.1 t.1,z.2 t.1 * t.2),
     fun t => (z.1.symm t.1,(z.2 (z.1.symm t.1))⁻¹ * t.2),
     by intro t; simp, by intro t; simp⟩,by intros; simp [mul_assoc]⟩

theorem classified : Function.Bijective (assemble (I := I) (H := H)) := by
  constructor
  · intro u v h
    have e (i : I) : (u.1 i, u.2 i * 1) = (v.1 i,v.2 i * 1) :=
      congrArg (fun f : Maps I H => f.val (i,1)) h
    exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (e i))
      (funext fun i => by simpa using congrArg Prod.snd (e i))
  · intro f
    let g (i : I) := (f.val (i,1)).1
    let t (i : I) := (f.val (i,1)).2
    have step (i : I) (x : H) : f.val (i,x) = (g i,t i*x) := by
      simpa [g,t] using f.property i 1 x
    have inj : Function.Injective g := by
      intro i j h
      have e : f.val (i,(t i)⁻¹) = f.val (j,(t j)⁻¹) := by rw [step,step,h,mul_inv_cancel,mul_inv_cancel]
      exact congrArg Prod.fst (f.val.injective e)
    have sur : Function.Surjective g := by
      intro j
      obtain ⟨⟨i,x⟩,h⟩ := f.val.surjective (j,1)
      rw [step] at h
      exact ⟨i,congrArg Prod.fst h⟩
    refine ⟨(Equiv.ofBijective g ⟨inj,sur⟩,t),Subtype.ext (Equiv.ext ?_)⟩
    rintro ⟨i,x⟩
    exact (step i x).symm

theorem count [Fintype I] [Fintype H] :
    Nat.card (Maps I H) = Fintype.card H ^ Fintype.card I * (Fintype.card I).factorial := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective assemble classified),Nat.card_prod,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fun,mul_comm]

theorem product {A L : Type} [Fintype A] [Fintype L] (I H : L → Type)
    [∀ l, Fintype (I l)] [∀ l, Fintype (H l)] [∀ l, Group (H l)] :
    Nat.card (A × ((l : L) → Maps (I l) (H l))) =
      Nat.card A * ∏ l, Fintype.card (H l) ^ Fintype.card (I l) * (Fintype.card (I l)).factorial := by
  rw [Nat.card_prod,Nat.card_pi]
  simp_rw [count]
end OrbitCounts
#print axioms OrbitCounts.product
