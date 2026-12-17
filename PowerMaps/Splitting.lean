import PowerMaps.Reconstruction
import PowerMaps.TorsionIso
namespace KernelIso
open Reconstruction
open scoped Classical
variable {A B : Type} [CommGroup A] [CommGroup B]
  (φ : B →* MulAut A) (K : Subgroup A)

def Stable := ∀ b : B, ∀ x ∈ K, φ b x ∈ K
def plus (b : B) := K ⊓ (delta φ b).ker
def minus (b : B) := K ⊓ (delta φ b).range

theorem sign (b : B) (x : A) : x ∈ plus φ K b ↔ x ∈ K ∧ φ b x = x :=
  and_congr_right' (ker φ b x)

theorem commutes (b c : B) (x : A) : φ c (delta φ b x) = delta φ b (φ c x) := by
  have h : φ c (φ b x) = φ b (φ c x) := by
    change (φ c * φ b) x = (φ b * φ c) x
    rw [← map_mul,← map_mul,mul_comm]
  change φ c (x / φ b x) = φ c x / φ b (φ c x)
  rw [map_div,h]

variable (st : Stable φ K)
include st in
theorem plusStable (b : B) : Stable φ (plus φ K b) := by
  intro c x hx
  refine ⟨st c x hx.1,?_⟩
  change delta φ b (φ c x) = 1
  rw [← commutes,show delta φ b x = 1 from hx.2,map_one]

include st in
theorem minusStable (b : B) : Stable φ (minus φ K b) := by
  intro c x hx
  obtain ⟨y,hy⟩ := hx.2
  exact ⟨st c x hx.1,φ c y,(commutes φ b c y).symm.trans (congrArg (φ c) hy)⟩

variable [Fintype A] [Fintype B] (cop : (Fintype.card A).Coprime (Fintype.card B))
include cop in
theorem trivialPart (b : B) (x : A) (h : x ∈ minus φ K b) (e : φ b x = x) : x = 1 := by
  obtain ⟨y,rfl⟩ := h.2
  exact disjoint φ cop b y e

def combine (b : B) : (plus φ K b × minus φ K b) →* K where
  toFun x := ⟨x.1.val * x.2.val,K.mul_mem x.1.property.1 x.2.property.1⟩
  map_one' := Subtype.ext (one_mul _)
  map_mul' _ _ := Subtype.ext (mul_mul_mul_comm _ _ _ _)

include cop st in
theorem splitBij (b : B) : Function.Bijective (combine φ K b) := by
  have cancel (x y : minus φ K b) (e : delta φ b x.val = delta φ b y.val) : x = y := by
    apply Subtype.ext
    apply div_eq_one.mp
    apply trivialPart φ K cop b _ ((minus φ K b).div_mem x.property y.property)
    apply (ker φ b _).mp
    rw [map_div,e,div_self']
  constructor
  · intro x y eq
    have a : x.1.val * x.2.val = y.1.val * y.2.val := congrArg Subtype.val eq
    have h := congrArg (delta φ b) a
    rw [map_mul,map_mul,show delta φ b x.1.val = 1 from x.1.property.2,
      show delta φ b y.1.val = 1 from y.1.property.2,one_mul,one_mul] at h
    have e := cancel _ _ h
    rw [e] at a
    exact Prod.ext (Subtype.ext (mul_right_cancel a)) e
  · intro x
    let d (x : K) : minus φ K b :=
      ⟨delta φ b x.val,K.div_mem x.property (st b x.val x.property),x.val,rfl⟩
    let T (u : minus φ K b) := d ⟨u.val,u.property.1⟩
    have inj : Function.Injective T := fun u v h => cancel u v (congrArg Subtype.val h)
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj (d x)
    have h : delta φ b u.val = delta φ b x.val := congrArg Subtype.val hu
    refine ⟨(⟨x.val/u.val,K.div_mem x.property u.property.1,?_⟩,u),Subtype.ext (div_mul_cancel _ _)⟩
    change delta φ b (x.val/u.val) = 1
    rw [map_div,h,div_self']

noncomputable def splitIso (st : Stable φ K) (cop : (Fintype.card A).Coprime (Fintype.card B))
    (b : B) := MulEquiv.ofBijective (combine φ K b) (splitBij φ K st cop b)

theorem fixedIf (st : Stable φ K) (cop : (Fintype.card A).Coprime (Fintype.card B))
    (b c : B) (x : plus φ K b × minus φ K b) :
    φ c (splitIso φ K st cop b x).val = (splitIso φ K st cop b x).val ↔
      φ c x.1.val = x.1.val ∧ φ c x.2.val = x.2.val := by
  change φ c (x.1.val*x.2.val) = x.1.val*x.2.val ↔ _
  rw [map_mul]
  constructor
  · intro e
    let y : plus φ K b × minus φ K b :=
      (⟨_,plusStable φ K st b c _ x.1.property⟩,⟨_,minusStable φ K st b c _ x.2.property⟩)
    have h : y = x := (splitBij φ K st cop b).1 (Subtype.ext e)
    exact ⟨congrArg (fun z => z.1.val) h,congrArg (fun z => z.2.val) h⟩
  · rintro ⟨a,d⟩; rw [a,d]
end KernelIso
#print axioms KernelIso.splitBij
