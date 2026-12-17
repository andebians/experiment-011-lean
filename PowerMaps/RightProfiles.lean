import PowerMaps.Names
namespace MarkerColumns
open GraphCount OrbitCounts
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {D : Set (ZMod q)} (u v : D) (ne : u ≠ v)
abbrev LY (q : ℕ) := Unit ⊕ Line q ⊕ Unit
def yName (D : Set (ZMod q)) : LY q → Prop × Set (Col D)
  | .inl _ => yKey D 1
  | .inr (.inl l) => (False,onLine D l)
  | .inr (.inr _) => (False,∅)

theorem ray (l : Line q) {t : ZMod q} (nt : t ≠ 0) :
    yKey D (rep l t) = (False,onLine D l) :=
  Prod.ext (propext ⟨fun h => (repNe l nt h).elim,False.elim⟩) (Set.ext (repOn l nt))

theorem yCover (D : Set (ZMod q)) (x : Normal q) : ∃ i, yName D i = yKey D x := by
  by_cases z : x = 1
  · exact ⟨.inl (),by rw [z]; rfl⟩
  by_cases h : ∃ c : Col D, dot x c = 0
  · obtain ⟨c,hc⟩ := h
    obtain ⟨l,t,n,rfl⟩ := classify x z c hc
    exact ⟨.inr (.inl l),(ray l n).symm⟩
  · push Not at h
    exact ⟨.inr (.inr ()),Prod.ext (by simp [yName,yKey,z]) (Set.ext fun i => by simp [yName,yKey,h])⟩

include ne in
theorem yInj : Function.Injective (yName D) := by
  have z (l : Line q) : onLine D l ≠ ∅ := by
    obtain ⟨c,_,_,a,_⟩ := two u v ne l
    exact (Set.nonempty_of_mem a).ne_empty
  rintro (_|l|_) (_|m|_) e <;> simp [yName,yKey,z,Ne.symm (z _),(lineInj u v ne).eq_iff] at *
  exact e

include ne in
theorem raySize (l : Line q) : Nat.card {x // yKey D x = (False,onLine D l)} = q-1 := by
  let f (t : (ZMod q)ˣ) : {x // yKey D x = (False,onLine D l)} :=
    ⟨rep l t.val,ray l t.ne_zero⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => Units.ext (repInj _ (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,h⟩
    have n : x ≠ 1 := by simpa [yKey] using congrArg Prod.fst h
    obtain ⟨c,_,_,a,_⟩ := two u v ne l
    have hc : c ∈ (yKey D x).2 := by rw [h]; exact a
    obtain ⟨m,t,nt,rfl⟩ := classify x n c hc
    rw [ray m nt] at h
    have eq := lineInj u v ne (congrArg Prod.snd h)
    subst m
    exact ⟨Units.mk0 t nt,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,ZMod.card_units]

theorem asCard (k : Normal q → Prop × Set (Col D)) (t : Prop × Set (Col D)) :
    massOf k (fun _ => 1) t = Nat.card {x // k x = t} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]; rfl

include ne in
theorem noRay : Nat.card {x // yKey D x = (False,∅)} = (q-2)*(q-1) := by
  have total := totalMass (yKey D) (fun _ => 1) (yName D) (yInj u v ne) (yCover D)
  have eq (x : Normal q) : yKey D x = yKey D 1 ↔ x = 1 :=
    ⟨fun h => by simpa [yKey] using congrArg Prod.fst h,fun h => by rw [h]⟩
  have first : Nat.card {x // yKey D x = yKey D 1} = 1 := by simp [eq]
  have size : Fintype.card (Line q) = 3+q*q := by
    rw [Fintype.card_congr (lineEquiv q)]
    simp [ZMod.card]; omega
  simp only [Fintype.sum_sum_type,yName,asCard,first,raySize u v ne,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_unit,one_mul,mul_one,size,
    Normal,Fintype.card_prod,Fintype.card_multiplicative,ZMod.card] at total
  have h : 2 ≤ q := (Fact.out : q.Prime).two_le
  have alg : 1 + ((3+q*q)*(q-1)+(q-2)*(q-1)) = q*(q*q) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,show 2+k-1 = k+1 by omega,show 2+k-2 = k by omega]
    ring
  exact Nat.add_left_cancel (Nat.add_left_cancel (total.trans alg.symm))
end MarkerColumns
