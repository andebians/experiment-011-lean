import Mathlib
namespace Moments
open MvPolynomial
variable {I J R T : Type} [Fintype I] [Fintype J] [CommRing R] [IsDomain R] [CharZero R]

private theorem newton (f : I → R) (g : J → R)
    (size : Fintype.card I = Fintype.card J)
    (mom : ∀ k, k ≤ Fintype.card I → ∑ i, f i ^ k = ∑ j, g j ^ k) :
    ∏ i, f i = ∏ j, g j := by
  classical
  have ps (k : ℕ) (hk : k ≤ Fintype.card I) :
      eval f (psum I R k) = eval g (psum J R k) := by
    simpa [psum] using mom k hk
  have es (k : ℕ) (hk : k ≤ Fintype.card I) :
      eval f (esymm I R k) = eval g (esymm J R k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases z : k = 0
      · simp [z,esymm]
      have h := ps k hk
      rw [psum_eq_mul_esymm_sub_sum I R k (by omega),
          psum_eq_mul_esymm_sub_sum J R k (by omega)] at h
      simp only [map_sub,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast] at h
      have sums : ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
          (fun a => a.1 ∈ Set.Ioo 0 k), (-1:R)^a.1 * eval f (esymm I R a.1) * eval f (psum I R a.2) =
          ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
          (fun a => a.1 ∈ Set.Ioo 0 k), (-1:R)^a.1 * eval g (esymm J R a.1) * eval g (psum J R a.2) := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨hm,_,hlt⟩ := Finset.mem_filter.mp ha
        have add := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
        rw [ih _ hlt (by omega),ps _ (by omega)]
      rw [sums] at h
      exact mul_left_cancel₀ (by exact mul_ne_zero (by simp) (Nat.cast_ne_zero.mpr z))
        (sub_left_inj.mp h)
  have top {A : Type} [Fintype A] (x : A → R) :
      eval x (esymm A R (Fintype.card A)) = ∏ i, x i := by
    unfold esymm
    rw [← Finset.card_univ,Finset.powersetCard_self]
    simp
  exact (top f).symm.trans ((es _ le_rfl).trans (by rw [size,top]))

private theorem newtonBag (a b : Multiset R) (size : a.card = b.card)
    (mom : ∀ k, k ≤ a.card → (a.map (· ^ k)).sum = (b.map (· ^ k)).sum) :
    a.prod = b.prod := by
  induction a using Quotient.inductionOn with
  | _ l =>
    induction b using Quotient.inductionOn with
    | _ m =>
      change l.length = m.length at size
      have h := newton l.get m.get (by simpa) (by
        intro k hk
        have e := mom k (by simpa using hk)
        change ((l.map (· ^ k)).sum) = ((m.map (· ^ k)).sum) at e
        rw [← List.sum_ofFn,← List.sum_ofFn]
        have sums (a : List R) : (List.ofFn fun i => a.get i ^ k).sum = (a.map (· ^ k)).sum := by
          change (List.ofFn ((fun x : R => x^k) ∘ a.get)).sum = _
          rw [← List.map_ofFn,List.ofFn_get]
        rw [sums,sums]; exact e)
      change l.prod = m.prod
      simpa [← List.prod_ofFn] using h
end Moments

namespace Moments
open MvPolynomial
variable {T : Type}
def mon (l : List T) (v : T → ℤ) := (l.map v).prod

theorem identify (a b : Multiset (T → ℤ))
    (mom : ∀ l : List T, l.length ≤ a.card → (a.map (mon l)).sum = (b.map (mon l)).sum) :
    a = b := by
  classical
  have size : a.card = b.card := by simpa [show mon ([] : List T) = fun _ => (1 : ℤ) by funext; simp [mon]] using mom [] (by simp)
  induction a using Multiset.induction_on generalizing b with
  | empty => exact (Multiset.card_eq_zero.mp size.symm).symm
  | @cons p a ih =>
    let A := p ::ₘ a
    have hit : p ∈ b := by
      by_contra miss
      have pick (v : T → ℤ) (hv : v ∈ b) : ∃ t, v t ≠ p t := by
        by_contra! h
        exact miss (funext h ▸ hv)
      choose t ht using pick
      let s := b.attach.toFinset.image (fun z => t z.val z.property)
      let L (v : T → ℤ) : MvPolynomial T ℤ := ∑ i ∈ s, C (v i - p i) * X i
      have nz (v : T → ℤ) (hv : v ∈ b) : L v ≠ 0 := by
        intro h
        let i := t v hv
        have hi : i ∈ s := Finset.mem_image.mpr ⟨⟨v,hv⟩,by simp,rfl⟩
        have e := congrArg (eval (fun j => if i = j then (1 : ℤ) else 0)) h
        simp [L, mul_ite, hi] at e
        exact ht v hv (sub_eq_zero.mp e)
      let W (k : ℕ) (l : List T) (v : T → ℤ) := C (mon l v) * L v ^ k
      have weighted (k : ℕ) (l : List T) (hk : l.length+k ≤ A.card) :
          (A.map (W k l)).sum = (b.map (W k l)).sum := by
        induction k generalizing l with
        | zero =>
          have h := congrArg (C : ℤ →+* MvPolynomial T ℤ) (mom l hk)
          simpa [A,W,map_multiset_sum,Function.comp_def] using h
        | succ k rec =>
          have step (v : T → ℤ) : W (k+1) l v =
              ∑ i ∈ s, (W k (i::l) v - C (p i) * W k l v) * X i := by
            unfold W
            rw [pow_succ, ← mul_assoc]
            conv_lhs => arg 2; unfold L
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [mon,List.map_cons,List.prod_cons,map_mul,map_sub]
            ring
          simp only [step,Multiset.sum_map_sum,Multiset.sum_map_mul_right,
            Multiset.sum_map_sub,Multiset.sum_map_mul_left]
          apply Finset.sum_congr rfl
          intro i _
          rw [rec (i::l) (by simp; omega),rec l (by omega)]
      have pr := newtonBag (A.map L) (b.map L) (by simpa [A] using size) (by
        intro k hk
        simp only [Multiset.card_map] at hk
        simpa [W,mon,Function.comp_def] using weighted k [] (by simpa using hk))
      have z : (A.map L).prod = 0 := by simp [A,show L p = 0 by simp [L]]
      obtain ⟨v,hv,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp (pr.symm.trans z))
      exact nz v hv h
    have sb := Multiset.cons_erase hit
    rw [← sb] at mom size ⊢
    simp only [Multiset.card_cons,Nat.succ.injEq] at size
    congr 1
    apply ih _ _ size
    intro l hl
    simpa using mom l (by simp;omega)
end Moments
#print axioms Moments.identify
