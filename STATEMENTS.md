# Main formal statements and their definitions

This file reproduces the main theorem statements of the Lean project together with the definitions
that occur in them, so that the correspondence with the paper `paper/PowerMaps.pdf` can be audited
without opening all modules. The code blocks are copied from the sources named above each item;
proofs are omitted, and the sources are authoritative. Numbers of theorems refer to version 2 of the
paper. `STATEMENTS.md` is documentation and is not compiled.

Variables declared by `variable` lines in the sources are listed before each block. All types are in
`Type` (universe 0).

## 1. Two powers determine all powers (Theorem 1)

Context: `A B A' B'` are finite commutative groups, `φ : B →* MulAut A` and `ψ : B' →* MulAut A'` are
the actions, `A ⋊[φ] B` is Mathlib's semidirect product.

```lean
-- PowerMaps/Primary.lean
def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p

-- PowerMaps/TwoPowers.lean
theorem twoPowers (ma : Fintype.card A = Fintype.card A') (nb : Fintype.card B = Fintype.card B')
    (cop : (Fintype.card A).Coprime (Fintype.card B))
    (f : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'))
    (u : ∀ x, f (x ^ rad (Fintype.card A)) = f x ^ rad (Fintype.card A))
    (v : ∀ x, f (x ^ rad (Fintype.card B)) = f x ^ rad (Fintype.card B)) :
    ∃ g : (A ⋊[φ] B) ≃ (A' ⋊[ψ] B'), ∀ x (t : ℤ), g (x^t) = g x ^ t
```

This is Theorem 1. `f` is an arbitrary bijection of the underlying sets, and `t : ℤ` includes zero
and negative exponents. The two groups are given by presentations with matching factor orders; the
reduction of unmatched presentations (Corollary 2) is proved in the paper only.

## 2. Tests on coloured trees and the branching bounds (Section 5)

`Test C` is the syntax of marked rooted trees. `mark S` puts the set `S` at the root, `join` glues
two trees at the root, `branch t` adds a new root below `t`. `contains n c x t` is the number of
assignments with the root at `x`, for the parent map `y ↦ y^n` and containment of the marks in the
colours `c`. This is the value of a test in Section 5, for a root at `x`.

```lean
-- PowerMaps/TreeTests.lean
inductive Test (C : Type) where
  | unit
  | mark (c : C)
  | join (a b : Test C)
  | branch (a : Test C)

-- PowerMaps/Containment.lean
def shape : Test (Set A) → Test Unit
  | unit => unit
  | mark _ => mark ()
  | join u v => join (shape u) (shape v)
  | branch u => branch (shape u)

-- PowerMaps/Containment.lean
noncomputable def contains (n : ℕ) (c : G → Set A) (x : G) : Test (Set A) → ℤ
  | unit => 1
  | mark s => if s ⊆ c x then 1 else 0
  | join u v => contains n c x u * contains n c x v
  | branch u => ∑ y, if y^n = x then contains n c y u else 0

-- PowerMaps/TreeSize.lean
def edges : Test Unit → ℕ
  | unit => 0
  | mark _ => 0
  | join a b => edges a + edges b
  | branch a => edges a + 1

-- PowerMaps/Bounded.lean
def glue (l : List (Test C)) := l.foldr join unit

-- PowerMaps/Bounded.lean
def allowed (w : ℕ) : ℕ → ℕ → Test C → Prop
  | 0, _, t => ∃ c, t = mark c
  | k+1, b, t => (∃ c, t = mark c) ∨
      ∃ l : List (Test C), l.length ≤ b ∧ (∀ z ∈ l, allowed w k w z) ∧ t = branch (glue l)

-- PowerMaps/PowerWidth.lean
def isEdge : Test (Set A) → Bool
  | branch _ => true
  | _ => false

-- PowerMaps/PowerWidth.lean
def thin (r w : ℕ) : ℕ → Test (Set A) → Prop
  | 0, t => ∃ s, t = mark s
  | k+1, t => (∃ s, t = mark s) ∨
      ∃ l : List (Test (Set A)), l.length ≤ w ∧ (l.filter isEdge).length ≤ r ∧
        (∀ z ∈ l, thin r w k z) ∧ t = branch (glue l)

-- PowerMaps/Separation.lean
def Stable (c : G → Set A) := ∀ s : Set A, ∃ H : Subgroup G, ∀ x, s ⊆ c x ↔ x ∈ H

-- PowerMaps/Separation.lean
def combined (c : ∀ i, B i → Set A) (x : ∀ i, B i) : Set A := {a | ∀ i, a ∈ c i (x i)}

-- PowerMaps/PrimaryTrees.lean
noncomputable def degree (G : Type) [CommGroup G] (p : ℕ) :=
  Nat.card (powMonoidHom (α := G) p).ker

-- PowerMaps/PowerWidth.lean
abbrev powerPart (G : Type) [CommGroup G] (p : ℕ) := (powMonoidHom (α := G) p).range

-- PowerMaps/PowerWidth.lean
noncomputable def powerRank (G : Type) [CommGroup G] (p : ℕ) :=
  Nat.log p (degree (powerPart G p) p)
```

* `Stable c` says that the elements whose colour contains a given set form a subgroup.
* `degree G p` is the number of elements killed by `p`, so `Nat.log p (degree G p)` is the rank of a
  `p`-group. `powerRank G p` is the rank of its image under the `p`-th power map.
* `thin r w k t` says that `t` has height at most `k`, and that below each nonroot vertex at most `r`
  of the glued factors are branches. The parameter `w` bounds the total number of glued factors,
  including marks. It only keeps the syntax finite.

Context for the next statements: `I` is a finite index type, `A` a finite type of colours, `B i` and
`B' i` are finite commutative groups for `i : I`.

```lean
-- PowerMaps/Complement.lean
theorem complement (p w N D : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (tests : ∀ i (t u : Test (Set A)), allowed (D i/p i) (N i+1) ((D i-1)/(p i-1)) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x)

-- PowerMaps/Uniform.lean
theorem rankComplement (p w N D : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (tests : ∀ i (t u : Test (Set A)), allowed (Nat.log (p i) (D i)) (N i+1) (Nat.log (p i) (D i)) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x)

-- PowerMaps/PowerRank.lean
theorem powerRankComplement (p w N D R : I → ℕ) (V : ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (decomp : ∀ i, V = p i * w i)
    (cop : ∀ i, (p i).Coprime (w i))
    (P : ∀ i, IsPGroup (p i) (B i)) (P' : ∀ i, IsPGroup (p i) (B' i))
    (c : ∀ i, B i → Set A) (d : ∀ i, B' i → Set A)
    (stab : ∀ i, Stable (c i)) (stab' : ∀ i, Stable (d i))
    (high : ∀ i, degree (B i) (p i) ≤ D i) (high' : ∀ i, degree (B' i) (p i) ≤ D i)
    (kill : ∀ i (x : B i), x^(p i^(N i+1)) = 1)
    (kill' : ∀ i (x : B' i), x^(p i^(N i+1)) = 1)
    (size : ∀ i, Fintype.card (B i) = Fintype.card (B' i))
    (r1 : ∀ i, powerRank (B i) (p i) ≤ R i)
    (r2 : ∀ i, powerRank (B' i) (p i) ≤ R i)
    (height : ∀ i, 0 < R i ∨ N i + 1 ≤ 1)
    (tests : ∀ i (t u : Test (Set A)), thin (R i) (Nat.log (p i) (D i)) (N i+1) t →
      shape u = shape t →
      (contains V (combined c) 1 u).toNat.factorization (p i) =
      (contains V (combined d) 1 u).toNat.factorization (p i)) :
    ∃ f : (∀ i, B i) ≃ (∀ i, B' i), (∀ x (n : ℤ), f (x^n) = f x ^ n) ∧
      ∀ x, combined c x = combined d (f x)

-- PowerMaps/PowerWidth.lean
theorem thinVertices {r w k : ℕ} {t : Test (Set A)} (ht : thin r w k t) :
    edges (shape t) ≤ ∑ i ∈ Finset.range k, r^i
```

These are Proposition 7, Theorem 9 and Theorem 10. Differences from the paper:

* The complements are given as products over `i` of `p i`-groups. The paper starts from an abelian
  group and its Sylow decomposition.
* The colours of both sides are subsets of one finite type `A` and are `Stable` on both sides. The
  paper pulls target colours back along a bijection.
* The hypothesis compares the `p i`-adic valuations of the values for all tests `u` that have the
  same shape as an allowed (or thin) test `t`.
* `thinVertices` counts edges. The number of vertices in the paper is larger by one.
* The case of rank zero requires height one, as in the paper.

The intersection lemma (Lemma 8):

```lean
-- PowerMaps/RankMeet.lean
def meetList (f : X → Subgroup G) : List X → Subgroup G
  | [] => ⊤
  | a :: l => f a ⊓ meetList f l

-- PowerMaps/Breadth.lean
theorem breadth (P : IsPGroup p G) (f : X → Subgroup G) (l : List X) :
    ∃ u : List X, u ⊆ l ∧ u.length ≤ Nat.log p (degree G p) ∧ meetList f u = meetList f l
```

## 3. Binary rows (Lemma 5)

```lean
-- PowerMaps/IntersectionCounts.lean
abbrev Rows (ι : Type) := List (ι → Bool)

-- PowerMaps/IntersectionCounts.lean
def hits (A : Rows ι) (s : List ι) : Nat :=
  (A.filter fun f => s.all f).length

-- PowerMaps/IntersectionCounts.lean
def Agree (A B : Rows ι) (k : Nat) : Prop :=
  ∀ s : List ι, s.length ≤ k → hits A s = hits B s

-- PowerMaps/IntersectionCounts.lean
theorem lower {A B : Rows ι} {k : Nat} (h : Agree A B k)
    (s : List ι) (bad : hits A s ≠ hits B s) : 2^k ≤ A.length

-- PowerMaps/IntersectionCounts.lean
theorem allCounts {A B : Rows ι} {k : Nat} (h : Agree A B k)
    (small : A.length < 2^k) (s : List ι) : hits A s = hits B s
```

The passage from groups to rows in Corollary 6 is proved in the paper only.

## 4. Single powers (Lemma 20)

Context: `G H` are finite groups, `p q` are primes. `Axis G p` consists of the elements killed by
`p`, including the identity.

```lean
-- PowerMaps/GraphCount.lean
abbrev Axis (G : Type) [Group G] (p : ℕ) := {x : G // x^p = 1}

-- PowerMaps/GradedMatch.lean
abbrev Neigh (q : ℕ) (x : Axis G p) := {y : Axis G q // Commute x.val y.val}

-- PowerMaps/GradedMatch.lean
noncomputable def profile (q : ℕ) (x : Axis G p) := (orderOf x.val,Nat.card (Neigh q x))

-- PowerMaps/GradedMatch.lean
def Hist (G H : Type) [Group G] [Group H] (p q : ℕ) :=
  ∀ t, Nat.card {x : Axis G p // profile q x = t} = Nat.card {y : Axis H p // profile q y = t}

-- PowerMaps/OnePower.lean
theorem individual (cop : p.Coprime q) (a : ∀ x : G, x^(p*q) = 1) (b : ∀ x : H, x^(p*q) = 1)
    (left : Hist G H p q) (right : Hist G H q p) (n : ℤ) :
    ∃ e : G ≃ H, ∀ x, e (x^n) = e x ^ n
```

The degrees counted here include the identity on both sides. This shifts each degree of the paper's
commuting graph by one and adds one vertex on each side.

## 5. The marker family (Section 7)

Context: `q` is prime, `K` is a field, `D E : Set (ZMod q)`. `Kernel D K` is the additive group of
`K`-valued functions on the columns, written multiplicatively, and `Normal q` is `(ZMod q)^3`,
written multiplicatively.

```lean
-- PowerMaps/MarkerColumns.lean
inductive Col (D : Set (ZMod q)) where
  | X (i : ZMod q)
  | Y (i : ZMod q)
  | Z (d : D)

-- PowerMaps/MarkerColumns.lean
abbrev Normal (q : ℕ) := Multiplicative (ZMod q) × Multiplicative (ZMod q) × Multiplicative (ZMod q)

-- PowerMaps/MarkerColumns.lean
abbrev Kernel (D : Set (ZMod q)) (K : Type) := Col D → Multiplicative K

-- PowerMaps/MarkerColumns.lean
def dot (b : Normal q) : Col D → ZMod q
  | X i => b.1.toAdd + i*b.2.2.toAdd
  | Y i => b.2.1.toAdd + i*b.2.2.toAdd
  | Z d => -b.1.toAdd + b.2.1.toAdd + d.val*b.2.2.toAdd

-- PowerMaps/MarkerColumns.lean
def Acts (χ : ZMod q → K) (φ : Normal q →* MulAut (Kernel D K)) :=
  ∀ b u c, (φ b u c).toAdd = χ (dot b c) * (u c).toAdd

-- PowerMaps/PowerIncidence.lean
structure Witness (G H : Type) [Group G] [Group H] (p q : ℕ) where
  f : G ≃ H
  left : ∀ x, f (x^p) = f x ^ p
  right : ∀ x, f (x^q) = f x ^ q

-- PowerMaps/Lines.lean
theorem groupToAffine {q p : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K p]
    {D E : Set (ZMod q)} [Fintype E] (hq : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (cop : p.Coprime q) {χ : ZMod q → K}
    (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (a : Acts χ φ) (a' : Acts χ ψ)
    (w : PowerIncidence.Witness (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) p q) :
    ∃ m c : ZMod q, m ≠ 0 ∧ E = (fun x => c + m*x) '' D

-- PowerMaps/AffineIso.lean
theorem affineToGroup {χ : ZMod q → K}
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (act : Acts χ φ) (act' : Acts χ ψ) (a c : ZMod q) (ha : a ≠ 0)
    (image : E = (fun x => c + a*x) '' D) :
    Nonempty ((Kernel D K ⋊[φ] Normal q) ≃* (Kernel E K ⋊[ψ] Normal q))

-- PowerMaps/AffineIso.lean
theorem classification {p : ℕ} [CharP K p] [Fintype E]
    (hq : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (cop : p.Coprime q) {χ : ZMod q → K}
    (faith : ∀ x, χ x = 1 ↔ x = 0)
    {φ : Normal q →* MulAut (Kernel D K)} {ψ : Normal q →* MulAut (Kernel E K)}
    (act : Acts χ φ) (act' : Acts χ ψ) :
    Nonempty (PowerIncidence.Witness (Kernel D K ⋊[φ] Normal q)
      (Kernel E K ⋊[ψ] Normal q) p q) ↔
    Nonempty ((Kernel D K ⋊[φ] Normal q) ≃* (Kernel E K ⋊[ψ] Normal q))
```

`Acts χ φ` is the diagonal action of the paper with `χ x = ζ^x`. These three statements give the
equivalence of (a), (b) and (c) in Theorem 18(ii); the step from (c) to (d) to (a) is trivial.

For part (i), context as above with `K` finite of characteristic `p`, `p q` distinct primes, `χ`
faithful, and `φ ψ` the diagonal actions for `D` and `E`:

```lean
-- PowerMaps/Individual.lean
theorem markerIndividual [Fintype D] [Fintype E] (u v : D) (r s : E)
    (ne : u ≠ v) (diff : r ≠ s) (eq : Fintype.card D = Fintype.card E) (n : ℤ) :
    ∃ e : (Kernel D K ⋊[φ] Normal q) ≃ (Kernel E K ⋊[ψ] Normal q),
      ∀ x, e (x^n) = e x ^ n
```

The histograms `MarkerColumns.leftHist` and `MarkerColumns.rightHist` in
`PowerMaps/DegreeFormula.lean` give the numbers of elements of each side with given order and degree
as explicit functions of `p`, `q`, `m` and `Q`. They contain the degree count in the proof of
Theorem 18(i).

## 6. Exact counts (Propositions 22 and 23)

```lean
-- PowerMaps/RowCount.lean
abbrev Transport (D E : Set (ZMod q)) :=
  {ac : ZMod q × ZMod q // ac.1 ≠ 0 ∧ E = (fun x => ac.2 + ac.1*x) '' D}

-- PowerMaps/RowCount.lean
abbrev Rows (D E : Set (ZMod q)) :=
  {r : Equiv.Perm (ZMod q) × Equiv.Perm (ZMod q) × (D ≃ E) //
    ∀ i (d : D), r.2.1 (i+d.val) = r.1 i + (r.2.2 d).val}

-- PowerMaps/RowCount.lean
theorem count (d e : D) (ne : d ≠ e) :
    Nat.card (Bool × Rows D E) = 2*q*Nat.card (Transport D E)

-- PowerMaps/GraphCount.lean
abbrev Full (G H : Type) [Group G] [Group H] (S : Set ℤ) :=
  {f : G ≃ H // ∀ x, ∀ n ∈ S, f (x^n) = f x ^ n}

-- PowerMaps/FreeCount.lean
def J (d N : ℕ) := d^(N/d) * (N/d).factorial

-- PowerMaps/LeftCount.lean
def many (Q s : ℕ) := Q^s - 1 - s*(Q-1)

-- PowerMaps/ClosedCount.lean
def pack (q m : ℕ) (f : ℕ → ℕ) :=
  f q^2 * f m * f 3^(q*m) * f 2^(q*(q-m))

-- PowerMaps/ClosedCount.lean
def total (q m : ℕ) (f : ℕ → ℕ) :=
  2*f q + f m + q*m*f 3 + q*(q-m)*f 2

-- PowerMaps/ClosedCount.lean
def XY (q m Q i j : ℕ) :=
  let n := 2*q+m
  let r := Q^n - 1 - n*(Q-1) - total q m (many Q)
  (J i (Q-1)^n * (pack q m (fun s => J i (many Q s)) * J i r)) *
   (pack q m (fun s => J j ((q-1)*Q^(n-s))) * J j ((q-2)*(q-1)*Q^n))

-- PowerMaps/ClosedCount.lean
theorem closedCount [Fintype E] [Fintype (Col E)] (big : 3 < q) (small : Fintype.card E < q)
    (d e : D) (ne : d ≠ e) (r s : E) (diff : r ≠ s) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ)
    (hu : (q : ZMod p) = u.val) (hv : (p : ZMod q) = v.val) :
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) {(p : ℤ),(q : ℤ)}) =
      2*q*Nat.card (Transport D E)*XY q (Fintype.card E) (Fintype.card K) (orderOf u) (orderOf v) ∧
    Nat.card (Full (Kernel D K ⋊[φ] Normal q) (Kernel E K ⋊[ψ] Normal q) Set.univ) =
      2*q*Nat.card (Transport D E)*XY q (Fintype.card E) (Fintype.card K) (p-1) (q-1)
```

`Full G H S` is the set of witnesses for the exponents in `S`. `Nat.card (Transport D E)` is
`τ(D,E)`, `many Q s` is `u_s`, and `XY q m Q i j` is the product `W(i,j)/(2q τ(D,E))` of the paper.
`orderOf u` and `orderOf v` are the orders of `q` modulo `p` and of `p` modulo `q`. In `RowCount.count`
the factor `Bool` stands for the orientation; that both orientations are realised by witnesses is part
of the proof of `closedCount`.

## 7. Asymptotics (Proposition 24)

```lean
-- PowerMaps/LogXY.lean
def coeff (q : ℕ) := (q-2)*(q-1)

-- PowerMaps/LogXY.lean
def dimM (q m : ℕ) := 2*q+m

-- PowerMaps/LogPack.lean
def terms (q m : ℕ) := 2+1+q*m+q*(q-m)

-- PowerMaps/LogFactorial.lean
noncomputable def entropy (x : ℝ) := x*(log x-1)

-- PowerMaps/LogFactorial.lean
noncomputable def scale (N : ℕ) := 1+log (N : ℝ)

-- PowerMaps/LogXY.lean
noncomputable def lead (q m Q i j : ℕ) :=
  entropy (↑(Q^dimM q m : ℕ))/i + entropy (↑(coeff q*Q^dimM q m : ℕ))/j

-- PowerMaps/LogXY.lean
def budget (q m : ℕ) := dimM q m + 2*terms q m + (3+dimM q m+terms q m) + 2

-- PowerMaps/LogXY.lean
theorem logXY {q m Q i j : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (hQ : 2 ≤ Q) (hi : 0 < i) (hj : 0 < j) :
    |log (XY q m Q i j : ℝ)-lead q m Q i j| ≤
    (budget q m:ℝ)*(↑(q*Q^(dimM q m-2):ℕ)*scale ((q+coeff q+1)*Q^dimM q m))

-- PowerMaps/Expansion.lean
theorem expansion {q m i j k l : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    (fun Q : ℕ => log (XY q m Q i j:ℝ)-log (XY q m Q k l:ℝ) -
      ((1/(i:ℝ)-1/k)*entropy (↑(Q^dimM q m:ℕ))+
       (1/(j:ℝ)-1/l)*entropy (↑(coeff q*Q^dimM q m:ℕ)))) =O[atTop]
       (fun Q : ℕ => (Q:ℝ)^(dimM q m-2)*log Q)

-- PowerMaps/Growth.lean
theorem growth {q m i j k l : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) (lt : m < q)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (positive : 0 < (1/(i:ℝ)-1/k)+(1/(j:ℝ)-1/l)*coeff q) :
    (fun Q : ℕ => log (XY q m Q i j:ℝ)-log (XY q m Q k l:ℝ)) =Θ[atTop]
      (fun Q : ℕ => (↑(q^3*Q^dimM q m:ℕ):ℝ)*log (↑(q^3*Q^dimM q m:ℕ):ℝ))

-- PowerMaps/Growth.lean
theorem equalProducts {i j k l : ℕ} (a : 1/(i:ℝ)-1/k = 0)
    (b : 1/(j:ℝ)-1/l = 0) (q m Q : ℕ) : XY q m Q i j = XY q m Q k l
```

The statements concern the products `XY`, for all natural `Q` and all positive `i j k l`, not only for
those that arise from groups. Proposition 24 follows by taking `i, j` as the orders of `q` modulo `p`
and `p` modulo `q`, `k = p-1`, `l = q-1`, and by cancelling the positive factor `2q τ(D,E)`. This last
step is in the paper only.

## 8. Remaining entries of the axiom report

In `allowed` the marks count towards the width, so `complement` and `rankComplement` assume agreement on fewer tests than
Proposition 7 and Theorem 9 of the paper. The vertex bound of Proposition 7 is `vertices` in `PowerMaps/TreeSize.lean`; it
is covered by the build and the kernel replay, not by the printed axiom report.

`MarkerColumns.leftHist` and `rightHist` are the degree distributions behind Theorem 18(i).

`MarkerRigidity.affine`, `seven` and `noMatchingSeven` are the first, elementary version of the
affine argument and the example over seven elements. `MarkerColumns.fraction` is an independent and
weaker lower bound for the number of witnesses in characteristic two at `q = 7`; it is superseded by
`closedCount` and is not used in version 2 of the paper.

## 9. Proved in the paper only

Corollary 2 (unmatched factor orders), Proposition 3 (intersection criterion), the reduction to
binary rows in Corollary 6, Theorem 12 except the upper bound in (i), Lemma 13, Corollary 14,
Theorem 16 (exponent four), Corollary 21 (number of classes), and the assembly of the relations (1).
