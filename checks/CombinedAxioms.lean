import Quasigroup
import Supplement
import Lean

/-!
Check every project declaration transitively, including private and
generated names. Hypotheses of a theorem do not count as axioms.
-/
open Lean Elab Command

/- Check the types of the four fields independently of the proof traversal. -/
section
open QIso QIso.Supplement
universe u v w
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Nontrivial V] {P : Subgroup (AddAut V)} (A : QIso.Supplement.Matrix.Frame P K)
    (i : (Clifford.motion P.subtype ⊤).Irreducible)
    (j : (Clifford.motion P.subtype ⊤).Primitive) (h : Nat.card V ^ 40 < Nat.card P) :
    LargeSection P (Nat.card V) := A.force_section i j h
section
open scoped Classical
open Tensor.Problem
example (p : ℕ) [Fact p.Prime] (h : AutOrderInput.{v} p) (Q : Tensor.Problem.{u,v,w} p)
    (pos : 0 < Q.a) (irr : Q.Irreducible) (prim : NaturalAction.Primitive Q)
    (big : p^(40*Q.a) < Q.imageSize) :
    ∃ A : Q.Anchor, NaturalAction.Constituent A.R ∧ A.R.index ≤ Nat.card Q.X ^ 2 ∧
      Nat.card (Subgroup.centralizer (A.R : Set Q.Marginal)) ≤ Nat.card Q.X :=
  primitive_with_index p h Q pos irr prim big
open Deletion
example {G : Type u} [Group G] {I : Type v} [Fintype I]
    {K : Type w} [Field K] {V : Type w} [AddCommGroup V] [Module K V]
    {F : Aug K I →ₗ[K] V} {ρ : G →* AddAut V}
    (two : 2 ≤ Fintype.card I) (onto : Function.Surjective F)
    (lift : ∀ σ : Equiv.Perm I, σ.sign = 1 → ∃ g, Induces F (ρ g) σ) :
    ∃ (a : G) (u : V), ∀ L : Submodule K V, u ∈ L → (∀ y ∈ L, ρ a y ∈ L) → L = ⊤ :=
  cyclic_quotient two onto lift
end
example {K : Type w} [Field K] {R : Type v} [Ring R] [Algebra K R] [Finite R] [Nontrivial R]
    (s : QIso.Supplement.Matrix.Simple R) (z : QIso.Supplement.Matrix.Central K R)
    (f : Module.End K R) (one : f 1 = 1) (mul : ∀ x y, f (x*y) = f x * f y) :
    ∃ u : Rˣ, ∀ x, x * (u : R) = (u : R) * f x := QIso.Supplement.Matrix.inner s z f one mul
example (p : ℕ) [Fact p.Prime] : Tensor.Problem.NaturalAction.ProjectiveLaw.{u,v,w} p :=
  projective_law p
example (p : ℕ) [Fact p.Prime] : MatrixAutomorphismInput.{v} p := matrix_automorphisms p
example (p : ℕ) [Fact p.Prime] : RowIdentification.{v,w} p := recognize_rows p
example (size : Factors.PrimitiveSize.{v}) (two : Factors.PairGeneration.{v})
    (out : Factors.Schreier.{v}) (rest : ∀ p : ℕ, [Fact p.Prime] → NonalternatingInput.{v} p) :
    Inputs.{v} := Inputs.of_full size two out rest
example (a : ComponentInput.{v}) : Factors.PrimitiveSize.{v} := a.full
example (a : Factors.PrimitiveSize.{v}) : ComponentInput.{v} := ComponentInput.of_full a
example : ComponentInput.{v} ↔ Factors.PrimitiveSize.{v} := component_iff_primitive
example (size : Factors.PrimitiveSize.{v}) : OrderInput.{v} := OrderInput.of_full size
example (a : OrderInput.{v}) : Factors.PrimitiveSize.{v} := a.full
example : OrderInput.{v} ↔ Factors.PrimitiveSize.{v} := order_iff_primitive
example {T X : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Finite X]
    (l : SLImage T) (na : Diagonal.Nonabelian T)
    (J : Subgroup (MulAut T)) (h : Primitive.ContainsInner J)
    (ρ : J →* Equiv.Perm X) (k : Function.Injective ρ) :
    Primitive.ComponentCost (Nat.card X) (Factors.bits J) := l.order na J h ρ k
example {T : Type v} [Group T] [IsSimpleGroup T] (l : SLImage T) (na : Diagonal.Nonabelian T) :
    IsSolvable (Factors.Out T) := l.solvable na
example {T K : Type v} [Group T] [IsSimpleGroup T] [Field K] [Finite K]
    {N : Type} [Fintype N] [DecidableEq N] (na : Diagonal.Nonabelian T)
    (π : Matrix.SpecialLinearGroup N K →* T) (onto : Function.Surjective π) :
    π.ker = Subgroup.center (Matrix.SpecialLinearGroup N K) := SL.kernel na onto
example {K V X : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Finite X] (dim : Module.finrank K V = 2) (large : 3 < Nat.card K)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ≤ 2 * Nat.card X := Index.line_lower dim large π faith
example {K V X : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Finite X] (hi : 2 < Module.finrank K V)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ^ (Module.finrank K V - 1) ≤ Nat.card X := Index.Linear.projective_lower hi π faith
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (dim : Module.finrank K V = 2) (large : 3 < Nat.card K) (a : Realization.LinearAut K V) :
    Outer.Direct (Recognition.Special K V).subtype a := ProjectiveLine.direct dim large a
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (dim : Module.finrank K V = 2) (large : 3 < Nat.card K) :
    derivedSeries (Factors.Out (Realization.LinearQuotient K V)) 2 = ⊥ :=
  Outer.line_series dim large
example {T X : Type v} [Group T] [Finite X] (c : LargeClassical T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut T) ≤ Primitive.budget (Nat.card X) :=
  c.order ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (hi : 9 ≤ Module.finrank K V) {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    15 * Nat.card K ^ (Module.finrank K V - 3) ≤ 16 * Nat.card X :=
  FullDegree.gain hi ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (hi : 7 ≤ Module.finrank K V) (q : 3 ≤ Nat.card K) {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    8 * Nat.card K ^ (Module.finrank K V - 3) ≤ 9 * Nat.card X :=
  FullDegree.nonbinary hi q ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (hi : 6 ≤ Module.finrank K V) {c : ℕ} (a : c+1 ≤ Nat.card K)
    {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    c * Nat.card K ^ (Module.finrank K V - 3) ≤ (c+1) * Nat.card X :=
  FullDegree.six hi a ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (hi : 6 ≤ Module.finrank K V) (h : FullDegree.Flat O) (a : (2 : K) ≠ 0)
    {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    Nat.card K ^ (Module.finrank K V - 2) ≤ Nat.card X :=
  FullDegree.flat_odd hi h a ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (d : Module.finrank K V = 6) (q : 3 ≤ Nat.card K)
    (h : Nat.card K ≠ 4) {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut (Projectivization (fullGroup O))) ≤
      Primitive.budget (Nat.card X) :=
  SmallDegree.six_other d q h ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (d : Module.finrank K V = 5) {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    ((Nat.card K).Prime → (Nat.card K-1)*Nat.card K ≤ Nat.card X) ∧
    ((∀ c, O.s.σ c = c) → Nat.card K*(Nat.card K+1) ≤ 2*Nat.card X) ∧
    (QIso.Hyperbolic.Twisted O.s →
      (Nat.card K-1)*(Nat.card K*Recognition.width O) + Nat.card K ≤ Nat.card X) :=
  FiveDegree.degree d ρ k
example {T X : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Finite X]
    (c : ClassicalFrom 5 T) (na : Diagonal.Nonabelian T)
    (J : Subgroup (MulAut T)) (h : Primitive.ContainsInner J)
    (ρ : J →* Equiv.Perm X) (k : Function.Injective ρ) :
    Primitive.ComponentCost (Nat.card X) (Factors.bits J) :=
  c.component na J h ρ k
example {T X : Type v} [Group T] [Finite X] (c : ClassicalFrom 7 T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut T) ≤ Primitive.budget (Nat.card X) :=
  c.order ρ k
example {T : Type v} [Group T] (h : ClassicalFrom 5 T) :
    IsSolvable (Factors.Out T) := h.solvable
example {T K V : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {J : Subgroup (V ≃ₗ[K] V)}
    (h : Module.finrank K V ≤ 6) (e : T ≃* Projectivization J)
    (c : Classical K V J) (na : Diagonal.Nonabelian T) :
    SLImage T ∨ Threshold.Test T := LowPolar.low e c h na
example {T K V : Type v} [Group T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {J : Subgroup (V ≃ₗ[K] V)}
    (e : T ≃* Projectivization J) (c : Classical K V J)
    (na : Diagonal.Nonabelian T) (n : ¬ SLImage T) :
    ∃ O : Polar.Model K V, J = fullGroup O ∧
      ((Module.finrank K V = 3 ∧ Hyperbolic.Twisted O.s) ∨
        (Module.finrank K V = 4 ∧ LowPolar.SplitCase O) ∨ 5 ≤ Module.finrank K V) :=
  LowPolar.outside_linear e c na n
example {T : Type v} [Group T] [Finite T] [IsSimpleGroup T]
    (na : Diagonal.Nonabelian T) (h : Nat.card T ≤ 2^42) : Threshold.Test T :=
  SmallRank.small_test na h
example {T : Type v} [Group T] [Finite T] [IsSimpleGroup T]
    (c : ClassicalFrom 0 T) (na : Diagonal.Nonabelian T) :
    SLImage T ∨ LargeClassical T ∨ Threshold.Test T := c.split na
example {T : Type w} [Group T] [Nontrivial T] {G : Type v} [Group G] [Finite G]
    [IsSimpleGroup G] (H : Subgroup G) (f : H →* T) (p : Function.Surjective f) :
    Overlap.leastIndex T ≤ Overlap.leastIndex G :=
  Sections.Occurs.le ⟨H,f,p⟩
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (cover : SectionCover.{v}) : Inputs.{v} := Inputs.of_sections size two out cover
example (F : Type v) [Field F] [Finite F] [CharP F 2] (s : Suzuki.Twist F) :
    ∃ g h : Suzuki.group s, Subgroup.closure {g,h} = ⊤ := Suzuki.generators s
example (F : Type v) [Field F] [Finite F] [CharP F 2] (s : Suzuki.Twist F) :
    Nat.card (Suzuki.group s) = (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 * (Nat.card F - 1)) :=
  Suzuki.order s
example (T : Type v) [Group T] (s : Suzuki.Image T) : Finite T := s.finite
example (T : Type v) [Group T] (s : Suzuki.Image T) : IsSimpleGroup T := s.simple
example (T : Type v) [Group T] (s : Suzuki.Image T) : Diagonal.Nonabelian T := s.nonabelian
example (T : Type v) [Group T] (s : Suzuki.Image T) :
    IsSolvable (Factors.Out T) := s.outer
example (T : Type v) [Group T] [Nontrivial T] (s : Suzuki.Image T) :
    Threshold.Test T := s.test
example {T : Type v} [Group T] (s : Suzuki.Image T)
    {X : Type w} [Finite X] (ρ : T →* Equiv.Perm X) (i : Function.Injective ρ) :
    ∃ n : ℕ, 2^n ≤ Nat.card X ∧ Nat.card (MulAut T) ≤ (2^n)^6 := s.estimate ρ i
example (F : Type v) [Field F] [Finite F] [CharP F 3] (s : Ree.Twist F) :
    ∃ g h : Ree.group s, Subgroup.closure {g,h} = ⊤ := Ree.generators s
example (F : Type v) [Field F] [Finite F] [CharP F 3] (s : Ree.Twist F) :
    Nat.card (Ree.group s) = (Nat.card F ^ 3 + 1) * (Nat.card F ^ 3 * (Nat.card F - 1)) :=
  Ree.order s
example (T : Type v) [Group T] (s : Ree.Image T) : Finite T := s.finite
example (T : Type v) [Group T] (s : Ree.Image T) : IsSimpleGroup T := s.simple
example (T : Type v) [Group T] (s : Ree.Image T) : Diagonal.Nonabelian T := s.nonabelian
example (T : Type v) [Group T] (s : Ree.Image T) :
    IsSolvable (Factors.Out T) := s.outer
example (T : Type v) [Group T] [Nontrivial T] (s : Ree.Image T) :
    Threshold.Test T := s.test
example {T : Type v} [Group T] (s : Ree.Image T)
    {X : Type w} [Finite X] (ρ : T →* Equiv.Perm X) (i : Function.Injective ρ) :
    27^2 ≤ Nat.card X ∧ Nat.card (MulAut T) ≤ Nat.card X ^ 4 := s.estimate ρ i
example (F : Type v) [Field F] [Finite F] [CharP F 2] (s : Suzuki.Twist F) :
    s.chart.short = Suzuki.group s := Suzuki.short_eq s
example (F : Type v) [Field F] [Finite F] [CharP F 3] (s : Ree.Twist F) :
    s.chart.short = Ree.group s := Ree.short_eq s
example (F : Type v) [Field F] [Finite F] [CharP F 3] (s : Ree.Twist F)
    {X : Type w} [Finite X] (ρ : Ree.group s →* Equiv.Perm X) (i : Function.Injective ρ) :
    Nat.card F ^ 2 ≤ Nat.card X := Ree.degree s ρ i
section
variable {I : Type} [Fintype I] {K G : Type v} [Field K] [Finite K] [Group G] [Finite G]
  {P : SimplyLaced.Form I} (D : SimplyLaced.LocalData P K G)
  (S : SimplyLaced.Shape P) (u : D.roots.Cartan)
example : 6 ≤ Nat.card I ∧ Nat.card I ≤ 8 := S.range D.obtuse
example : Diagram.Small D.frame.adjacent := D.small S
example : ∃ g h : G, Subgroup.closure {g,h} = ⊤ := D.pair S u
example {X : Type w} [Finite X] (ρ : G →* Equiv.Perm X) (j : Function.Injective ρ) :
    Nat.card K ^ (2*Nat.card I - 1) ≤ Nat.card X := SimplyLaced.LocalData.degree u S ρ j
example : Fusion.Power G (Nat.card K ^ (3*P.positiveRoots.card + 3*Nat.card I)) :=
  SimplyLaced.LocalData.power u S
end
section
variable {K F G : Type v} [Field K] [Field F] [Algebra F K] [Group G]
  [Finite K] [Finite F] [Finite G] {L : Hexagon.Edge F K} {C : Hexagon.Coroots L G}
example (H : MixedPair.Pinned G) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := H.pair
example {F K : Type v} [Field F] [Field K] [Subsingleton Fˣ] [Subsingleton Kˣ]
    {S : MixedPair.Axes F K G} (p : S.Path) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ :=
  p.pair_binary
example (H : SimplyLaced.Pinned G) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := H.pair
example (H : Hexagon.Pinned G) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := H.pair
example (D : Hexagon.Gallery C) : Nat.card G ≤ (Nat.card K * Nat.card F)^7 := D.order
example [Nontrivial G] (h : Hexagon.Covered G) : Threshold.Test G := h.test
example (h : Hexagon.Covered G) : IsSolvable (Factors.Out G) := h.solvable
example (D : Hexagon.Gallery C) (size : 2 < Nat.card K) (p : ℕ) [CharP F p] {m n : ℕ}
    (e : Nat.card K = p^m) (r : Nat.card F = p^n) :
    Nat.card (MulAut G) ≤ (Nat.card K * Nat.card F)^7 *
      ((if Nat.card K = Nat.card F then 4 else 1) * (m*n)) := D.estimate size p e r
example : Hexagon.PositiveOrder C ↔ Hexagon.Relations C := Hexagon.positive_iff_relations
example : Nonempty (Hexagon.Gallery C) ↔ Hexagon.Relations C := Hexagon.gallery_iff_relations
example (D : Hexagon.Gallery C) : D.U = C.tail true 0 := D.positive_unique
example (D : Hexagon.Gallery C) : Subgroup.center G = ⊥ := D.centerless
example (D : Hexagon.Gallery C) : Function.Injective (MulAut.conj : G →* MulAut G) :=
  D.faithful_conjugation
example {B : Hexagon.Coroots (Hexagon.Edge.split F) G} (D : Hexagon.Gallery B)
    (s : 2 < Nat.card F) : IsSimpleGroup G ∧ Diagonal.Nonabelian G := D.split_simple s
example {B : Hexagon.Coroots (Hexagon.Edge.split F) G} (D : Hexagon.Gallery B)
    (s : 2 < Nat.card F) : ExplicitModel G := D.split_explicit s
example {r : Module.finrank F K = 3} {B : Hexagon.Coroots (Hexagon.Edge.cubic r) G}
    (D : Hexagon.Gallery B) : IsSimpleGroup G ∧ Diagonal.Nonabelian G := D.cubic_simple
example {r : Module.finrank F K = 3} {B : Hexagon.Coroots (Hexagon.Edge.cubic r) G}
    (D : Hexagon.Gallery B) : ExplicitModel G := D.cubic_explicit
example (R : Hexagon.Relations C) : Nat.card (C.tail true 0) = (Nat.card K * Nat.card F)^3 :=
  R.cardinal
example (R : Hexagon.Relations C) (s : 2 < Nat.card K) : Hexagon.Covered G := R.covered s
example (R : Hexagon.Relations C) (s : 2 < Nat.card K) (a : Hexagon.RootData K F G) :
    Hexagon.RootModel G := R.model s a
example (h : Hexagon.RootModel G) (s : 2^26 < Nat.card (MulAut G)) {X : Type w} [Finite X]
    (ρ : G →* Equiv.Perm X) (i : Function.Injective ρ) :
    ∃ m : ℕ, 5 ≤ m ∧ 2^m ≤ Nat.card X ∧ Nat.card (MulAut G) ≤ Nat.card X^(m+1) :=
  h.estimate s ρ i
example (r : Hexagon.RootModel G)
    (J : Subgroup (MulAut G)) (h : Primitive.ContainsInner J)
    {X : Type w} [Finite X] (ρ : J →* Equiv.Perm X) (i : Function.Injective ρ)
    (s : 2^26 < Nat.card J) : Primitive.ComponentCost (Nat.card X) (Factors.bits J) :=
  r.component J h ρ i s
end
example (T : Type v) [Group T] : SimplyLaced.Model T ↔
    ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
      (Q : SimplyLaced.Form J) (_ : SimplyLaced.Shape Q),
      Nontrivial T ∧ Nonempty (SimplyLaced.SimpleMaps Q L T) := Iff.rfl
example (T : Type v) [Group T] : SimplyLaced.Model T ↔
    ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
      (Q : SimplyLaced.Form J) (_ : SimplyLaced.Shape Q),
      Nonempty (SimplyLaced.RankTwo Q L T) := SimplyLaced.model_iff_rankTwo
example {I : Type} [Fintype I] {K G : Type v} [Field K] [Group G] [Nontrivial G]
    {P : SimplyLaced.Form I} (D : SimplyLaced.SimpleMaps P K G) (S : SimplyLaced.Shape P)
    (i : I) : Function.Injective (D.j i) := D.faithful S i
example (T : Type v) [Group T] : SimplyLaced.Model T ↔
    ∃ (J L : Type v) (_ : Fintype J) (_ : Field L) (_ : Finite L)
      (Q : SimplyLaced.Form J) (_ : SimplyLaced.Shape Q),
      Nonempty (SimplyLaced.LocalData Q L T) := SimplyLaced.model_iff_local
section
variable {J K G : Type v} [Fintype J] [Field K] [Finite K] [Group G] [Nontrivial G]
  {Q : SimplyLaced.Form J} (W : SimplyLaced.Planes Q K G) (T : SimplyLaced.Shape Q)
example : SimplyLaced.Model G := W.model T
example : ExplicitModel G := W.explicit T
example (i : J) : Function.Injective (W.j T i) := W.injective T i
example : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := W.pair T
example [Finite G] [IsSimpleGroup G] : IsSolvable (Factors.Out G) := W.outer T
example [Finite G] [IsSimpleGroup G] : Threshold.Test G := W.test T
end
example (T : Type v) [Group T] : ExplicitModel T ↔
    ClassicalFrom 0 T ∨ Suzuki.Image T ∨ Ree.Image T ∨ Hexagon.RootModel T ∨
      SimplyLaced.Model T ∨ TwoLengths.Presented T ∨ Octagon.Covered T ∨ Witt.Model T := Iff.rfl
example {T : Type v} [Group T] (m : SimplyLaced.Model T) :
    ExplicitModel T := Or.inr (Or.inr (Or.inr (Or.inr (.inl m))))
example {T : Type v} [Group T] (m : TwoLengths.Presented T) :
    ExplicitModel T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (.inl m)))))
example {T : Type v} [Group T] (m : SimplyLaced.Model T) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := m.pair
example {T : Type v} [Group T] [Finite T] [IsSimpleGroup T] (m : SimplyLaced.Model T) :
    IsSolvable (Factors.Out T) ∧ Threshold.Test T ∧ Fusion.Power T (Nat.card (MulAut T)) :=
  ⟨m.outer,m.test,m.power⟩
section
open Subgroup
variable {T : Type v} [Group T] [Finite T] {X : Type w} [Finite X]
example {C R : Subgroup T} (p : Unital.Pairing C R) {s k m : ℕ}
    (b : Nat.card R*s^2 ≤ Nat.card T) [MulAction T X]
    (q : Fusion.Counts C X k m) {x : X} (n : MulAction.stabilizer C x ≠ ⊤) :
    Nat.card C*s ≤ m := p.moved b q n
example {d : ℕ} (l : Fusion.Line T d)
    (ρ : T →* Equiv.Perm X) (i : Function.Injective ρ) : d ≤ Nat.card X := l.degree ρ i
example [IsSimpleGroup T] (p : Fusion.Power T (Nat.card (MulAut T))) :
    Threshold.Test T := p.test
variable {I : Type u} {F : Type v} [Field F] [Finite F] [Finite I]
  {s : ℕ} (D : Fusion.Directions I F T) (h : D.Independent) (n : 2*s ≤ Nat.card I)
example : D.record.ker.index = Nat.card F ^ Nat.card I := D.index h
example (G : Type v) [Group G] (ρ : T →* G) (b : ρ (D.z 1) ≠ 1)
    (c : ∀ a : F, a ≠ 0 → ∃ g : G, g * ρ (D.z 1) = ρ (D.z a) * g) :
    Fusion.Line G (Nat.card F ^ (s+1)) := D.image h n ρ b c
example (c : D.Fused) {a : ℕ} (v : Nat.card T ≤ Nat.card F^a) (u : 4 ≤ s)
    (t : a*2 ≤ (s+1) * min 40 (s+2))
    (p : ∃ x y : T, closure {x,y} = ⊤) : Fusion.Power T (Nat.card (MulAut T)) :=
  D.price h n c v u t p
end
section
open QuadraticLabels
variable {I B : Type u} [Finite I] [Finite B] {G F A : Type v} [Group G] [Finite G]
  [Field F] [Finite F] [CharP F 2] [AddCommGroup A] [Finite A] [Module (ZMod 2) A]
  {ι : Multiplicative A →* G} (D : Frame I ι F) (P : Fusion.Directions B F G)
  (h : P.Independent) (n : 8 ≤ Nat.card B) (l : 2 ≤ Nat.card I)
  (e : ∀ a, ι (QuadraticLabels.lift D.L a) = P.line a)
  (c : ∀ i t b, Commute (P.x i t) (ι b))
example {X : Type w} [Finite X] (ρ : G →* Equiv.Perm X) (i : Function.Injective ρ) :
    Nat.card F ^ 9 ≤ Nat.card X := D.degree P h n l e c ρ i
example (a : Nat.card (MulAut G) ≤ Nat.card F ^ 90) :
    Fusion.Power G (Nat.card (MulAut G)) := D.power P h n l e c a
example [IsSimpleGroup G] (a : Nat.card (MulAut G) ≤ Nat.card F ^ 90) :
    Threshold.Test G := (D.power P h n l e c a).test
example {d : ℕ} : Fusion.Evidence G d ↔ Fusion.Line G d ∨ Amplification.Model G d := Iff.rfl
end
section
variable {I J : Type u} {G F : Type v} [Group G] [Finite G] [Field F] [Finite F]
  [CharP F 2] [Finite J] {D : CentralCoordinates.Array I F G}
  (m : D.Moves) (b : D.Abelian) (P : Fusion.Directions J F G) (h : P.Independent)
  (n : 8 ≤ Nat.card J) (l : 3 ≤ Nat.card I) (e : D.z = P.line)
  (c : ∀ i t, ∀ z ∈ D.entries, Commute (P.x i t) z)
example : Amplification.Model G (Nat.card F ^ 9) := m.certificate b P h n l e c
example {X : Type w} [Finite X] (ρ : G →* Equiv.Perm X) (j : Function.Injective ρ) :
    Nat.card F ^ 9 ≤ Nat.card X := (m.certificate b P h n l e c).degree ρ j
end
section
open QIso.Supplement.RootSystem
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
    {G : Type v} [Group G] {P : Panels.Frame I K G} (D : Chart P R) [Fintype R]
example (l : List I) : word P l ∈ torus P ∨ ∃ i, P.neg i ≤ Hexagon.move (word P l) D.U :=
  D.descent l
example : Nat.card D.positions ≤ 2 ^ Nat.card R := D.bound
variable [Finite G] [∀ i, Finite (K i)] (i : I) (p : ℕ) [∀ j, CharP (K j) p]
example : D.U.normalizer = D.B := D.normalizer p
variable [IsSimpleGroup G] [Fact p.Prime] {l : List I} {f : Equiv.Perm I}
    (r : Reverses P l f)
example : (D.chambers i p r).Strong := D.strong i p r
example (a : Nat.card I ≤ 4) : IsSolvable (Factors.Out G) := D.outer i p r a
example [Fintype I] {q N d : ℕ} (a : Nat.card I ≤ 4)
    (b : (∏ x, Nat.card (D.A x)) ≤ q ^ N) (c : (∏ j, Nat.card (K j)) ≤ q ^ d) :
    Nat.card (MulAut G) ≤ q ^ (3*N + 2*d) := D.automorphisms i p r a b c
end
section
variable {G F K : Type v} [Group G] [Finite G] [IsSimpleGroup G]
    [Field F] [Finite F] [Field K] [Finite K]
example : Nat.card TwoLengths.Long ≤ 12 := TwoLengths.Long.bound
example : Nat.card TwoLengths.Short ≤ 12 := TwoLengths.Short.bound
example (T : TwoLengths.Presented G) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := T.pair
example (T : TwoLengths.Presented G) : IsSolvable (Factors.Out G) := T.outer
example {P : TwoLengths.Frame F F G} (T : TwoLengths.Data P) [Subsingleton Fˣ] :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := T.binary
example {P : TwoLengths.Frame F F G} (T : TwoLengths.Data P) (c : TwoLengths.Split P) :
    ∃ E : Panels.Chambers P (ringChar F), E.Sizes (Nat.card F) 24 4 := T.split_sizes c
example [Algebra F K] {P : TwoLengths.Frame F K G} (T : TwoLengths.Data P)
    (d : Module.finrank F K = 2) (c : (TwoLengths.axes P).Twisted) :
    ∃ E : Panels.Chambers P (ringChar F), E.Sizes (Nat.card F) 36 6 := T.twisted_sizes d c
end
section
variable {G F K : Type v} [Group G] [Finite G] [IsSimpleGroup G]
    [Field F] [Finite F] [Field K] [Finite K]
example (T : TwoLengths.Presented G) :
    Nat.card (MulAut G) ≤ Overlap.leastIndex G ^ 24 := T.index_bound
example (T : TwoLengths.Presented G) : Threshold.Test G := T.test
example {P : TwoLengths.Frame F K G} (T : TwoLengths.Data P) (m : TwoLengths.Multipliers P)
    (p : ℕ) [CharP F p] [CharP K p] : Nonempty T.Family := T.family m p
example {P : TwoLengths.Frame F F G} (T : TwoLengths.Data P) (c : TwoLengths.Split P)
    (q : 8 ≤ Nat.card F) : Fusion.Power G (Nat.card (MulAut G)) := T.split_large c q
example [Algebra F K] {P : TwoLengths.Frame F K G} (T : TwoLengths.Data P)
    (d : Module.finrank F K = 2) (c : (TwoLengths.axes P).Twisted) (q : 32 ≤ Nat.card F) :
    Fusion.Power G (Nat.card (MulAut G)) := T.twisted_large d c q
end
section
variable {G F K : Type v} [Group G] [Finite G] [IsSimpleGroup G]
    [Field F] [Finite F] [Field K] [Finite K]
example (h : TwoLengths.Presented G) : ExplicitModel G := h.explicit
example (h : TwoLengths.Presented G) : Fusion.Power G (Nat.card (MulAut G)) := h.power
example {P : TwoLengths.Frame F F G} (T : TwoLengths.Data P) (s : TwoLengths.Split P) :
    Fusion.Power G (Nat.card (MulAut G)) := T.split_power s
example [CharP F 2] {P : TwoLengths.Frame F F G} (T : TwoLengths.Data P)
    (s : TwoLengths.Split P) (r : T.Family) : (r.coords s).Moves := r.moves s
example [Algebra F K] {P : TwoLengths.Frame F K G} (T : TwoLengths.Data P)
    (d : Module.finrank F K = 2) (s : (TwoLengths.axes P).Twisted) :
    Fusion.Power G (Nat.card (MulAut G)) := T.twisted_power d s
end
section
open Octagon
variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}
  {P : Link S G} [Finite F] [Finite G]

example (h : P.Ends) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := P.generators h
example (h : P.Intervals) : Nat.card P.U = Nat.card F^12 := h.cardinal
example (h : P.Intervals) : Nat.card G ≤ Nat.card F^28 := h.order
example (h : P.Intervals) : Nat.card (MulAut G) ≤ Nat.card F^30 := h.automorphisms
example (h : P.Intervals) : IsSolvable (Factors.Out G) := h.solvable
example (h : P.Intervals) : Nonempty (IndependentShears.Family Bool F G) := h.two_rows
example (h : P.Intervals) : Amplification.Model G (Nat.card F^3) := by
  obtain ⟨d⟩ := h.two_rows
  simpa using d.certificate
example (h : Octagon.Covered G) : ExplicitModel G := h.explicit
example (h : Octagon.Covered G) : Fusion.Power G (Nat.card (MulAut G)) := h.power
example [IsSimpleGroup G] (h : Octagon.Covered G) : Threshold.Test G := h.test
end
section
open Witt MulAction
variable {G : Type v} [Group G] [Finite G] {X : Type w} [Finite X]
  [MulAction G X] [FaithfulSMul G X]
example (D : Witt.Action G X) :
    ∃ a b : G, orderOf a = 23 ∧ orderOf b = 7 ∧ Subgroup.closure {a,b} = ⊤ := D.generating
example (D : Witt.Action G X) : Nat.card (MulAut G) ∣ 2 * Nat.card G := D.automorphisms
example (D : Witt.Action G X) : Nat.card (Factors.Out G) ∣ 2 :=
  D.recognized.outer_card D.automorphisms
example (D : Witt.Action G X) (J : Subgroup (MulAut G)) (h : Primitive.ContainsInner J)
    (Y : Type u) [MulAction J Y] [IsPretransitive J Y] [Finite Y] [FaithfulSMul J Y] :
    Primitive.ComponentCost (Nat.card Y) (Factors.bits J) := D.component J h Y
example (m : Witt.Model G) : ExplicitModel G := m.explicit
variable [IsSimpleGroup G] (na : Diagonal.Nonabelian G)
include na
example {S : Witt.Octads X 1} (t : IsMultiplyPretransitive G X 4)
    (d : Witt.Preserves G S) : Witt.Action G X := d.four t (Witt.even_action na)
example {S : Witt.Octads X 2} (t : IsMultiplyPretransitive G X 5)
    (d : Witt.Preserves G S) : Witt.Action G X := d.five t (Witt.even_action na)
example (m : Witt.Model G) : Threshold.Test G := m.test na
example (m : Witt.Model G) : IsSolvable (Factors.Out G) := m.outer na
end
section
open Witt MulAction
variable {G : Type v} [Group G] [Finite G] {X : Type w} [Finite X]
  [MulAction G X] [FaithfulSMul G X]
example (D : Witt.Plane G X) {a b : G} (h : orderOf a = 7) (k : orderOf b = 11) :
    Subgroup.closure {a,b} = ⊤ := D.generate h k
example (D : Witt.Plane G X) : Nat.card (Factors.Out G) ∣ 4 := D.out_dvd
example (D : Witt.Plane G X) : Nat.card (MulAut G) ≤ 2^21 := D.automorphisms
example {S : Witt.Octads X 0} (t : IsMultiplyPretransitive G X 3)
    (d : Witt.Preserves G S) (v : Witt.EvenAction G X) :
    Nat.card G = 443520 := (d.three t v).order
example {S : Witt.Octads X 0} (t : IsMultiplyPretransitive G X 3)
    (d : Witt.Preserves G S) (v : Witt.EvenAction G X) {a b : G}
    (h : orderOf a = 7) (k : orderOf b = 11) :
    Subgroup.closure {a,b} = ⊤ := (d.three t v).generate h k
end
section
open QIso.Separation
open Module Subgroup
universe t
variable {G : Type u} [Group G] {D V : Type v} [Field D] [AddCommGroup V] [Module D V]
  {K W : Type t} [Field K] [AddCommGroup W] [Module K W]
  {C Z : Type w} [Field C] [Algebra D C] [Algebra K C] [AddCommGroup Z] [Module C Z]
  {ρ : G →* AddAut V} {T : Subgroup (W ≃ₗ[K] W)}
  {α : G →* (Z ≃ₗ[C] Z)} {β : T →* (Z ≃ₗ[C] Z)}
  {A : ScalarChart D V C Z} {B : ScalarChart K W C Z}
example [Nontrivial W] (a : A.Extends ρ α) (b : B.Extends (additive T.subtype) β)
    (d : Dense ρ D) (r : RankOneOperators T) (p : Perfect (⊤ : Subgroup G))
    (q : Perfect (⊤ : Subgroup T)) (h : ProjectivelyEqual α.range β.range) :
    ∃ (φ : G →* T) (f : W ≃+ V) (δ : C), Function.Surjective φ ∧ δ ≠ 0 ∧
      (∀ x, A.incl (f x) = δ • B.incl x) ∧
      Set.range (algebraMap D C) = Set.range (algebraMap K C) ∧
      ∀ g x, f ((φ g).val x) = ρ g (f x) :=
  homothetic_descent a b d r p q h
end
section
open Witt MulAction
open scoped Pointwise
variable {G : Type v} [Group G] [Finite G] {X : Type w} [Finite X]
  [MulAction G X] [FaithfulSMul G X]
example {S : Little X 0} (d : PreservesLittle G S) (v : EvenAction G X)
    (t : IsMultiplyPretransitive G X 4) : Eleven G X := d.eleven v t
example {S : Little X 1} (d : PreservesLittle G S) (v : EvenAction G X)
    (t : IsMultiplyPretransitive G X 5) : Twelve G X := d.twelve v t
example (D : Eleven G X) : ∃ a : G, orderOf a = 8 := D.eight D.signed
example (D : Eleven G X) {x y : G} (a : orderOf x = 11) (b : orderOf y = 8) :
    Subgroup.closure {x,y} = ⊤ := D.generate a b
example (D : Eleven G X) : Nat.card (MulAut G) ∣ 2 * Nat.card G := D.aut_dvd
example (D : Eleven G X) : IsSolvable (Factors.Out G) := D.outer
example (D : Twelve G X) : ∃ x y : G, Subgroup.closure {x,y} = ⊤ := D.pair
example (D : Twelve G X) (P : Sylow 11 G) {z : X}
    (h : P.toSubgroup.normalizer ≤ stabilizer G z) :
    Nat.card (orbit (stabilizer (MulAut G) P) (stabilizer G z)) ≤ 2 := D.two h
example (D : Twelve G X) : Nat.card (MulAut G) ∣ 4 * Nat.card G := D.aut_dvd
example (D : Twelve G X) : Nat.card (Factors.Out G) ∣ 4 := D.out_dvd
example (D : Twelve G X) : IsSolvable (Factors.Out G) := D.outer
example [Nontrivial G] (D : Twelve G X) : Threshold.Test G := D.test
end
section
open QIso.Tensor QIso.Tensor.Problem QIso.Tensor.Problem.NaturalAction QIso.Twins
open Subgroup
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {R : Subgroup Q.Marginal} {S : Subgroup Q.flip.Marginal}
example (r : Large R) (s : Large S) (α : (R ⧸ center R) ≃* (S ⧸ center S)) :
    ∃ β : R ≃* S, Pair.Lifts α β ∧
      (∀ β' : R ≃* S, Pair.Lifts α β' → β' = β) ∧
      (ExactLift.Intertwines (action R) (action S) β ∨
        ExactLift.Intertwines (dualAction p (action R)) (action S) β) :=
  ExactLift.natural r s α
end
section
open Diagonal Factors Overlap JointWeight Equiv
variable {I : Type u} [Fintype I] [LinearOrder I] {T : I → Type v}
  [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {G : Type w} [Group G] [Finite G] {α : Type u} [Fintype α] [Nonempty α]
  (ρ : G →* Perm α) (π : G →* (∀ i, T i)) [IsSolvable π.ker]
  (P : Table α) (faithful : Function.Injective ρ) (acts : ∀ a, P.Iso P (ρ a))
  (onto : Function.Surjective π) {c : ℝ} (linear : LinearEstimate.{u,v,u} T c)
  (hc : 2 ≤ c) (na : ∀ i, Nonabelian (T i))
include faithful acts onto linear hc na in
example : ∑ i, Real.logb 2 (leastIndex (T i)) ≤ 2*c*Real.logb 2 (Fintype.card α) :=
  JointWeight.product ρ π P faithful acts onto linear hc na
end
section
open JointWeight Factors Equiv
example (b : RemainingBases.{u}) (o : RemainingOuter.{u}) :
    Tensor.Problem.ClassicalFacts.{u,u,u} 40 ∧ PrimitiveSize.{u} ∧ AutSquare.{u} ∧
      OuterMass.{u} := facts b o
example (o : OuterOrder.{u}) : AutSquare.{u} ∧ OuterMass.{u} ∧ RemainingOuter.{u} :=
  ⟨o.square,o.mass,o.remaining⟩
variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α] {a : ℝ}
example (m : PrimitivePrice.{u}) (j : PrimitiveLinear.{u} a) (o : OuterMass.{u})
    (P : Table α) (ρ : G →* Perm α) (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 10*linearConstant a*Real.logb 2 (Fintype.card α) :=
  JointWeight.mass m j o P ρ faithful acts
example (b : AutSquare.{u}) (N : Subgroup G) [N.Normal] :
    ∃ J : Subgroup G, NormalGate.Restriction N J ∧
      Real.logb 2 J.index ≤ xi N * (2 + Real.logb 2 (2 + xi N)) :=
  JointWeight.restriction b N
end
section
open scoped Classical
open Consistency Glue Glue.Active Glue.Family FibreAction OrbitLabels
variable {I G H : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
  {π : H →* G} [Fintype I] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]
  {D : Extension T π} {na : ∀ i, Diagonal.Nonabelian (T i)}
example {B : Board H} {y : I → B.X} (r : Sees D B y) (i : I) (x : ∀ i, T i) :
    OrbitLabels.action D B na (D.shift x) (OrbitLabels.mark D B i (y i)) =
      OrbitLabels.mark D B i (y i) ↔ x i = 1 :=
  OrbitLabels.fixes na r i x
example {n : ℕ} (k : ℕ) (h : 2 ≤ n) :
    Nat.card (OrbitLabels.Grid n k I) ≤ (FibrePrice.scale n k)^4 :=
  OrbitLabels.small k I h
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
  {a M : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
example (F : SimpleBuild C.K) (A : FibreAction.Frame C M) :
    Nonempty (FibreNode.Route (F.flat C.D) (FibreNode.nonab F) (OrbitLabels.Slots F.Index M)) :=
  ⟨OrbitLabels.route F A⟩
end
section
open Diagonal Factors Overlap JointWeight SimpleOrders Equiv
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]
example (na : Nonabelian T) : SimpleOrders.MatrixSource T ↔ ClassicalFrom 0 T :=
  SimpleOrders.matrix_iff na
example : SimpleOrders.Bound T ↔ Nat.card (MulAut T) ≤ leastIndex T ^ 16 := Iff.rfl
example (a : Nonclassical.{u}) : SimpleOrders.Residual.{u} := a.residual
example (a : Seven.{u}) (o : OuterOrder.{u}) (na : Nonabelian T)
    (h : ∀ n, ¬ Alternating T n) (c : ¬ ClassicalFrom 0 T) :
    Nat.card (MulAut T) ≤ leastIndex T ^ 8 := a.power o na h c
example (a : SimpleOrders.Residual.{u}) :
    Tensor.Problem.ClassicalFacts.{u,u,u} 40 ∧ PrimitivePrice.{u} ∧ LogSquare.{u} ∧
      AutBound.{u} 16 ∧ Choices.{u} 20 := a.laws
variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α] {c : ℝ}
example (a : SimpleOrders.Residual.{u}) (j : PrimitiveLinear.{u} c) (P : Table α) (ρ : G →* Perm α)
    (f : Function.Injective ρ) (e : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 40*linearConstant c*Real.logb 2 (Fintype.card α) :=
  a.table j P ρ f e
example (a : SimpleOrders.Residual.{u}) (N : Subgroup G) [N.Normal] :
    ∃ J : Subgroup G, NormalGate.Restriction N J ∧
      Real.logb 2 J.index ≤ xi N * (16 + Real.logb 2 (2 + xi N)) := a.restriction N
end
section
open Diagonal Factors Overlap JointWeight TableWeight Equiv
example : TableWeight.PrimitiveThree.{u} ↔ ∀ (X : Type u) [Fintype X] [DecidableEq X]
    (J : Subgroup (Perm X)), 5 ≤ Fintype.card X → MulAction.IsPreprimitive J X →
      ¬ alternatingGroup X ≤ J → Nat.card J ≤ 3^Fintype.card X := Iff.rfl
example (o : OuterOrder.{u}) : TableWeight.Costs.{u} := TableWeight.outer_costs o
example (m : TableWeight.PrimitiveThree.{u}) : TableWeight.Costs.{u} := m.costs
variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α]
example (m : TableWeight.PrimitiveThree.{u}) (j : PrimitiveLinear.{u} 40)
    (o : OuterMass.{u}) (P : Table α) (ρ : G →* Perm α)
    (f : Function.Injective ρ) (e : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 112 * Real.logb 2 (Fintype.card α) := TableWeight.of_three m j o P ρ f e
example : OuterMass.{u} ↔ ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T],
    Nonabelian T → xi (Out T) ≤ Primitive.lg (leastIndex T) := Iff.rfl
example (o : OuterMass.{u}) (P : Table α) (ρ : G →* Perm α)
    (f : Function.Injective ρ) (e : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 12 * Real.logb 2 (Fintype.card α) := TableWeight.bound o P ρ f e
example (s : Schreier.{u}) (P : Table α) (J : Subgroup (Perm α)) (le : J ≤ P.aut) :
    omegaSum J ≤ 12 * Real.logb 2 (Fintype.card α) :=
  TableWeight.bound (OuterMass.of_schreier s) P J.subtype J.subtype_injective
    (fun x => le x.property)
example (o : OuterMass.{u}) (P : Table α) (τ : G →* Perm (Fin 3)) (r l s : τ.ker →* Perm α)
    (f : ∀ x y, r x = r y → l x = l y → s x = s y → x = y)
    (e : ∀ g, P.Isotopy P (r g) (l g) (s g)) :
    omegaSum G ≤ 24 * Real.logb 2 (Fintype.card α) :=
  TableWeight.latin o P τ r l s f e
example (o : OuterMass.{u}) (b : SimpleOrders.LogSquare.{u}) (P : Table α) (ρ : G →* Perm α)
    (f : Function.Injective ρ) (e : ∀ g, P.Iso P (ρ g)) {r : ℝ} (h : Cap G r) :
    xi G ≤ 60 * Real.sqrt r * Real.logb 2 (Fintype.card α) :=
  TableWeight.capped o b P ρ f e h
example {K V : Type u} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Nontrivial V] {P : Subgroup (AddAut V)} (A : QIso.Supplement.Matrix.Frame P K)
    (i : (Clifford.motion P.subtype ⊤).Irreducible)
    (j : (Clifford.motion P.subtype ⊤).Primitive) (h : Nat.card V ^ 4 < Nat.card P) :
    SectionAt P (Nat.card V) := A.fourth i j h
example {V : Type u} [AddCommGroup V] [Finite V] [Nontrivial V]
    {P : Subgroup (AddAut V)} (i : (Clifford.motion P.subtype ⊤).Irreducible)
    (j : (Clifford.motion P.subtype ⊤).Primitive) (h : Nat.card V ^ 4 < 4 * Nat.card P)
    (o : OuterOrder.{u}) :
    ∃ (R : Subgroup P) (_ : R.Normal) (_ : Moving.Quasi R) (_ : Nontrivial (R ⧸ Subgroup.center R)),
      R.index * leastIndex (R ⧸ Subgroup.center R) ≤ Nat.card V^2 :=
  TableWeight.primitive_index o i j h
example (o : OuterMass.{u}) {E : Type u} [Group E] [Finite E] [Nontrivial E]
    {p : ℕ} (e : Elementary E p) (H : Subgroup (MulAut E)) :
    TableWeight.weight.total H ≤ (9/2) * bits E - 2 :=
  TableWeight.linear_margin o (TableWeight.bare_costs o).2 e H
open scoped Classical in
example {I : Type u} [LinearOrder I] [Fintype I]
    {T : I → Type v} [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (H : Subgroup (∀ i, T i)) (na : ∀ i, Nonabelian (T i)) (D : Finset I) :
    ∑ i ∈ D.filter (fun i => ¬ Contained H i), TableWeight.value (T i) ≤
      3 * Primitive.lg H.index := TableWeight.missing_cost H na D
example {E : Type u} [Group E] [Finite E] [Nontrivial E]
    {p : ℕ} (e : Elementary E p) {H : Subgroup (MulAut E)}
    (irr : Irreducible H) [IsSolvable H] : 16 * Nat.card H ≤ Nat.card E^5 :=
  TableWeight.soluble_five e irr
example {X : Type u} [Finite X] [Nontrivial X] (J : Subgroup (Perm X))
    [IsSolvable J] [MulAction.IsPreprimitive J X] : 16 * Nat.card J ≤ Nat.card X^6 :=
  TableWeight.affine_six J
open StandardSocles
example (a : Orders.{u}) : SimpleOrders.Residual.{u} := a.residual
example (b : MinimalBase.{u}) : SimpleOrders.Seven.{u} := b.seven
example (b : MinimalBase.{u}) (o : OutsideOuter.{u}) :
    SimpleOrders.Residual.{u} := (b.orders o).residual
example (b : MinimalBase.{u}) (o : OutsideOuter.{u}) (P : Table α) (ρ : G →* Perm α)
    (f : Function.Injective ρ) (e : ∀ g, P.Iso P (ρ g)) {r : ℝ} (h : Cap G r) :
    xi G ≤ 60 * Real.sqrt r * Real.logb 2 (Fintype.card α) :=
  TableWeight.capped o.remaining.mass (b.orders o).residual.local_bound.simple P ρ f e h
end
section
open Factors
example {E : Type u} [Group E] [Finite E] [Nontrivial E]
    {p : ℕ} (e : Elementary E p) {H : Subgroup (MulAut E)}
    (irr : Irreducible H) [IsSolvable H] : 4 * Nat.card H ≤ Nat.card E^4 :=
  TableWeight.soluble_four e irr
example {X : Type u} [Finite X] [Nontrivial X] (J : Subgroup (Equiv.Perm X))
    [IsSolvable J] [MulAction.IsPreprimitive J X] : 4 * Nat.card J ≤ Nat.card X^5 :=
  TableWeight.affine_five J
example {l r m q d f u w : ℕ} (p : l.Prime) (h : 0 < r) (e : l^r = m^2)
    (a : 3 ≤ q) (b : f ≤ q-1) (n : 4*m+u ≤ 4*d)
    (cost : w ≤ f*(q-1)*l^(r*(r+1))*q^u) : 4*w ≤ (q^d)^4 :=
  QIso.Supplement.Index.abelian_tensor p h e a b n cost
end
section
example {G : Type u} [Group G] {M : Type v} [AddCommGroup M] {ρ : Cross.Rep G M}
    (h : Soluble.Linear.Powers ρ 0) : Subsingleton M := by
  have e : (1 : AddMonoid.End M) = 0 := h 1
  have zero (x : M) : x = 0 := congrArg (fun f : AddMonoid.End M => f x) e
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

open Gluing
universe u₁
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M] [Finite M]
    [DistribMulAction G M] {C : Type w} [Group C] {D : Type u₁} [Group D] [Finite D]
    [IsSolvable D] [DistribMulAction C M] [DistribMulAction D M]
    {p b N : ℕ} [Fact p.Prime] (h : Mixed.Actions C D M p N)
    (s : Mixed.MatrixSolver.{u,v,w} C M) (x : Mixed.Input G) (q : Mixed.Maps G C D M)
    (P : Patch G M) (w : M)
example [Module (ZMod p) M] :
    let z := MixedDimension.mixed h s G x q P w
    z.calls ≤ (1+N)*Module.finrank (ZMod p) M^10 ∧ ∀ g, P.error g = w ↔ z.reply.val.denotes g :=
  MixedDimension.complete h s x q P w
example (g : G) :
    (MixedDimension.mixed h s G x q P w).reply.val.denotes g ↔
    (Mixed.mixed h s G x q P w).reply.val.denotes g :=
  MixedDimension.agrees h s x q P w g
example :
    let z := MixedDimension.original_limit h s G x q P w
    z.calls = (MixedDimension.mixed h s G x q P w).calls ∧
      z.calls ≤ MixedDimension.bill N (MixedDimension.dim p M) ∧
      z.calls ≤ Mixed.budget N (Mixed.width M) :=
  MixedDimension.original_bound h s x q P w
example [Module (ZMod p) M] (fee : MatrixCost.Charge s b) :
    let z := MatrixCost.replay h fee G x q P w
    let a := Module.finrank (ZMod p) M
    z.requests ≤ N*a^10 ∧ z.work ≤ b*z.requests ∧ z.work ≤ b*(N*a^10) :=
  Requests.measured h fee x q P w
end
section
open DigitTrace
example {k j i a : ℕ} {x : Log k ⟨a,2^(22*j)⟩} (h : DigitRequests.Bound x (2^i*2^(39*j))) :
    x.detail.requests ≤ k*2^(i+39*j) ∧ x.detail.work ≤ k*2^(i+61*j) :=
  DigitRequests.Bound.totals h
example {L d z a b t h : ℕ} (r : FlagRun.Room (L*d) (FlagRun.size (L*d)))
    (visited : a ≤ ShearBill.available (L*d)*t) (old : t+b ≤ 2^h)
    (p : Log (a+b) (ShearBill.prices d z L)) (w : DigitRequests.Bound p (ShearRequests.rate d z L)) :
    ShearBill.total t p ≤ 2^(h+2*L*d^2/z+1+FlagRun.size (L*d)+112*PositionScan.units (L*d)) :=
  ShearRequests.precise r visited old p w
end
section
open Short NormalGate
variable {P : Type u} [Group P] [Finite P] {G : Type v} [Group G] [Finite G]
  {f : P →* G} (onto : Function.Surjective f) {S D T : List P} {N J : Subgroup G}
  (gen : groupOf S = ⊤) (den : groupOf D = f.ker) (span : groupOf (T.map f) = N)
  (R : Restriction N J)
  {X : Type w} [MulAction P X] [Finite X] [DecidableEq X] {V : List X} {m : ℕ}
  (base : Sims.Base (⊤ : Subgroup P) V) (degree : Nat.card X ≤ m)
include onto gen den span base degree
include R in
example (g : P) :
    QuotientGate.probe (Sims.member V m) S D T (Sims.fuel m V.length) g = true ↔ f g ∈ J :=
  QuotientGate.at_base onto (Sims.decides degree base) gen den span R base degree g
example [N.Normal] (a : JointWeight.AutSquare.{v}) :
    let L := QuotientGate.scan (Sims.member V m) S D T (Sims.fuel m V.length)
    ∃ B : Subgroup G, Restriction N B ∧
      Real.logb 2 B.index ≤ Factors.xi N * (2 + Real.logb 2 (2 + Factors.xi N)) ∧
      groupOf L.2 = B.comap f ∧ groupOf (L.2.map f) = B ∧
      Function.Bijective (fun i : Fin L.1.length => (f (L.1.get i) : G ⧸ B)) := by
  obtain ⟨B,p,h,k,t,q,_⟩ := QuotientGate.restriction onto gen den span base degree (k := 2) a
  exact ⟨B,p,by simpa only [Nat.cast_ofNat] using h,k,t,q⟩
end
section
open PairedForms Multiplicative
variable {F E G : Type v} [Field F] [Field E] [Group G] [Finite G] [Finite F]
    {I B C : Type u} [Fintype I] [Finite B] [Finite C] {K : I → Type v} [∀ i, Field (K i)]
    {P : Panels.Frame I K G} {p : ℕ} [Fact p.Prime] {D : Panels.Chambers P p}
    {L : Multiplicative F →* G} (A : Pairs B L)
example (T : Involution F E) (i j : Bool) :
    T.form (T.u i) (T.v j) = if i = j then 1 else 0 := T.dual i j
example (M : D.Sizes (Nat.card F) 24 4)
    (S : Blocks C F L) (b : A.toBlocks.Apart S) (r : PairedForms.Transitive L)
    (l : 7 ≤ Nat.card B + Nat.card C) (k : (2 : F) ≠ 0)
    (h : ∀ i t s, ⁅S.x i t,S.y i s⁆ = L (ofAdd (2*t*s))) :
    Fusion.Power G (Nat.card (MulAut G)) := M.odd A S b r l k h
example [CharP F 2] (M : D.Sizes (Nat.card F) 24 4)
    {S : CentralCoordinates.Array C F G} (R : Pairs B S.z) (m : S.Moves) (b : S.Abelian)
    (n : S.z (ofAdd 1) ≠ 1) (l : 4 ≤ Nat.card B) (s : 3 ≤ Nat.card C)
    (u : ∀ i t, ∀ z ∈ S.entries, Commute (R.x i t) z)
    (v : ∀ i t, ∀ z ∈ S.entries, Commute (R.y i t) z) :
    Fusion.Power G (Nat.card (MulAut G)) := M.even R m b n l s u v
example [Algebra F E] [Finite E] (M : D.Sizes (Nat.card F) 36 6)
    (d : Module.finrank F E = 2)
    (S : Blocks C E L) (b : A.toBlocks.Apart S)
    (r : PairedForms.Transitive L) (l : 10 ≤ Nat.card B + Nat.card C * 2)
    (h : ∀ i x y a, x*y^Nat.card F + x^Nat.card F*y = algebraMap F E a →
      ⁅S.x i x,S.y i y⁆ = L (ofAdd a)) :
    Fusion.Power G (Nat.card (MulAut G)) := M.twisted d A S b r l h
end
example (a : BaseInput.{v}) : RemainingBases.{v} := a.remaining
example (a : RemainingBases.{v}) : OrderInput.{v} := a.order
example (a : RemainingBases.{v}) (p : PairInput.{v}) : SimpleOrderInput.{v} := a.test p
example (a : RemainingBases.{v}) (p : PairInput.{v}) (s : SchreierInput.{v}) :
    Inputs.{v} := Inputs.of_fusion a p s
example (a : BaseInput.{v}) (T : Type v) [Group T] [Finite T] [IsSimpleGroup T]
    (na : Diagonal.Nonabelian T) (alt : ∀ n, ¬ Factors.Alternating T n)
    (cl : ¬ ExplicitModel T) (J : Subgroup (MulAut T)) (h : Primitive.ContainsInner J)
    (gt : 2^26 < Nat.card J) (X : Type v) [Finite X] [Nontrivial X] [MulAction J X]
    (m : MulAction.IsPreprimitive J X) (f : Function.Injective (MulAction.toPermHom J X)) :
    ∃ S : Set X, S.ncard ≤ (if Nat.card X ≤ 24 then 7 else if Nat.card X < 32 then 5 else 6) ∧
      ∀ g : J, (∀ x ∈ S, g • x = x) → g = 1 := a T na alt cl J h gt X m f
example (a : BaseInput.{v}) (p : PairInput.{v}) (s : SchreierInput.{v}) :
    Inputs.{v} := Inputs.of_bases a p s
example (a : BaseInput.{v}) : OrderInput.{v} := a.order
example (a : BaseInput.{v}) (p : PairInput.{v}) : SimpleOrderInput.{v} := a.test p
example (a : AutCover.{v}) : SimpleOrderInput.{v} := a.residual
example (rest : SimpleOrderInput.{v}) (T : Type v) [Group T] [Finite T] [IsSimpleGroup T] :
    Diagonal.Nonabelian T → (∀ n, ¬ Factors.Alternating T n) → ¬ ExplicitModel T →
      ¬ Hexagon.Covered T → Threshold.Test T := rest T
example {T K V : Type v} [Group T] [Finite T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {O : Polar.Model K V}
    (A : Polar.Chart O 2) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, (Nat.card K+1) * Nat.card (LowPolar.fixedUnits O.s) ≤ 16 * orderOf t :=
  SmallRank.joint_order A large e
example {T : Type v} [Group T] [IsSimpleGroup T] (h : SLImage T) (na : Diagonal.Nonabelian T) :
    ClassicalFrom 0 T := h.classical na
example {T K V : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {O : Polar.Model K V}
    (h : 7 ≤ Module.finrank K V) (d : Module.finrank K V ≤ 31)
    (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card T ≤ Overlap.leastIndex T ^ 20 := PolarIndex.medium h d e
example {T K V : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {O : Polar.Model K V}
    (h : 7 ≤ Module.finrank K V) (d : Module.finrank K V ≤ 72)
    (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card (MulAut T) ≤ Overlap.leastIndex T ^ 40 := PolarIndex.direct h d e
example {T X : Type v} [Group T] [IsSimpleGroup T] [Finite X]
    (l : LinearImage T) (na : Diagonal.Nonabelian T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut T) ≤ Primitive.budget (Nat.card X) :=
  l.order na ρ k
example {K V X : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Finite X] (hi : 4 < Module.finrank K V)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ^ (Module.finrank K V - 1) ≤ Nat.card X ∧
    (Nat.card K = 2 → 2*(2^(Module.finrank K V-1)-1) ≤ Nat.card X) :=
  Index.Linear.projective_degree hi π faith
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (hi : 2 < Module.finrank K V) :
    derivedSeries (Factors.Out (Realization.LinearQuotient K V)) 3 = ⊥ := Outer.ordinary_series hi
section
open scoped Pointwise
variable {G L : Type v} [Group G] [Field L] {p : ℕ}
example [Finite L] [Fact p.Prime] [Algebra (ZMod p) L] (R : Hexagon.Axis L G)
    (f : MulAut G) (h : f • R.pos = R.pos) (k : f • R.negRoot = R.negRoot) :
    ∃ a : Lˣ, ∃ σ : L ≃ₐ[ZMod p] L, ∀ x, f (R.X x) = R.X (a*σ x) :=
  R.opposed p h k
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)]
    {P : Panels.Frame I K G} (D : Panels.Chambers P p)
example {A : Subgroup (MulAut G)} [∀ i, Finite (K i)] (w : P.Permutes A) :
    derivedSeries w.action.ker 2 = ⊥ := w.metabelian
variable [Finite G]
example (j : I) : D.V ⊓ (D.B ⊔ P.neg j) = P.neg j := D.recover j
example : P.Permutes D.both := D.permutes
example [Fact p.Prime] (d : Diagram.Small P.adjacent) :
    Nat.card (MulAut G) ≤ Nat.card G^2 := D.square d
example [Fact p.Prime] (d : Diagram.Small P.adjacent) :
    IsSolvable (Factors.Out G) := D.outer d
example [Fact p.Prime] (h : Nat.card I ≤ 4) : IsSolvable (Factors.Out G) :=
  D.four_outer h
example [Fact p.Prime] (h : Nat.card I ≤ 4) : Nat.card (MulAut G) ≤ Nat.card G ^ 2 :=
  D.four_square h
example (h : D.Strong) :
    D.torus.index ≤ Nat.card D.U ^ 2 * Nat.card D.positions := h.cost
example [Fintype I] [Fact p.Prime] {q N r : ℕ} (C : D.Sizes q N r) :
    Nat.card (MulAut G) ≤ q ^ (3*N + 2*r) := C.count
example [Fintype I] [Fact p.Prime] {q N r : ℕ} (C : D.Sizes q N r) :
    IsSolvable (Factors.Out G) := C.outer
example (h : Panels.Covered G) (b : Fusion.Power G (Nat.card G^2)) :
    Fusion.Power G (Nat.card (MulAut G)) := h.power b
end
example (a : SchreierInput.{v}) (G : Type v) [Group G] [Finite G] [IsSimpleGroup G] :
    Diagonal.Nonabelian G → (∀ n, ¬ Factors.Alternating G n) →
    ¬ ExplicitModel G → ¬ Hexagon.Covered G → ¬ Panels.Covered G → IsSolvable (Factors.Out G) := a G
example {T : Type v} [Group T] [Finite T] [IsSimpleGroup T]
    (r : ClassicalFrom 0 T) (h : Diagonal.Nonabelian T) : IsSolvable (Factors.Out T) :=
  r.outer h
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (d : Module.finrank K V = 4) (q : Nat.card K = 2)
    (s : LowPolar.SplitCase O) : Nonempty (fullGroup O ≃* Equiv.Perm (Fin 6)) :=
  BinaryFour.symmetric O d q s
example (a : OrderInput.{v}) (T : Type v) [Group T] [Finite T] [IsSimpleGroup T] :
    Diagonal.Nonabelian T → (∀ l, ¬ Factors.Alternating T l) → ¬ ExplicitModel T →
      ∀ (J : Subgroup (MulAut T)) (h : Primitive.ContainsInner J) (B : Subgroup J), IsCoatom B →
        ¬ (Primitive.inside h).range ≤ B → 2^26 < Nat.card J →
          Primitive.ComponentCost B.index (Factors.bits J) := a T
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : ∀ p : ℕ, [Fact p.Prime] → RepresentationInput.{v} p) :
    Inputs.{v} := Inputs.of_representation size two out rest
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : ∀ p : ℕ, [Fact p.Prime] → LinearOrderInput.{v} p) :
    Inputs.{v} := Inputs.of_linear_order size two out rest
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : SimpleOrderInput.{v}) :
    Inputs.{v} := Inputs.of_simple_order size two out rest
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : ∀ p : ℕ, [Fact p.Prime] → AutOrderInput.{v} p) :
    Inputs.{v} := ⟨size,two,out,rest⟩
example (p : ℕ) [Fact p.Prime] (a : ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T],
    Diagonal.Nonabelian T → (∀ n, ¬ Factors.Alternating T n) → ¬ ExplicitModel T →
    ¬ Hexagon.Covered T →
      ∃ t : T, Nat.card (MulAut T) ≤ Threshold.height t ^ 40) :
    Tensor.Problem.NaturalAction.PrimitiveLaw.{u,v,w} p 40 := primitive_of_test p a
example (p : ℕ) [Fact p.Prime] (rest : AutOrderInput.{v} p) :
    Tensor.Problem.NaturalAction.PrimitiveLaw.{u,v,w} p 40 := primitive_of_automorphisms p rest
example {T : Type v} [Group T] [Nontrivial T] :
    Threshold.Test T ↔ ∃ t : T, Nat.card (MulAut T) ≤
      (max (2^40) (max (Overlap.leastIndex T) (orderOf t))) ^ 40 := Iff.rfl
example (p : ℕ) : LinearOrderInput.{v} p ↔ RepresentationInput.{v} p := order_iff_representation p
example {N : Type} [Fintype N] [DecidableEq N] {K : Type v} [Field K] [Finite K]
    : ∃ x y : Matrix.SpecialLinearGroup N K, Subgroup.closure {x,y} = ⊤ := SL.pair
example {T : Type v} [Group T] (h : SLImage T) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := h.pair
example {T : Type v} [Group T] [Finite T] [Nontrivial T] (h : SLImage T) :
    LinearImage T ∨ OrderTest T := h.split
example {G D V : Type v} [Group G] [Field D] [Finite D]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (t : G ⧸ Subgroup.center G) :
    orderOf t * Nat.card (Subgroup.center G) ≤ Nat.card V :=
  Orders.projective_element faith lin d t
example {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V)
    (test : OrderTest (G ⧸ Subgroup.center G)) : Nat.card G ≤ Nat.card V ^ 19 :=
  test.bound faith lin d dim
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (h : 5 ≤ Module.finrank K V) :
    ∃ x y : Projectivization (⊤ : Subgroup (V ≃ₗ[K] V)), Subgroup.closure {x,y} = ⊤ :=
  (LinearImage.model h).pair
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (h : 5 ≤ Module.finrank K V) :
    IsSimpleGroup (Projectivization (fullGroup O)) := Simplicity.polar_simple h O
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (h : 2 ≤ Module.finrank K V) (t : 2 < Module.finrank K V ∨ 3 < Nat.card K) :
    IsSimpleGroup (Realization.LinearQuotient K V) := Simplicity.linear_simple h t
example {G : Type v} [Group G] (h : ClassicalFrom 5 G) : IsSimpleGroup G := h.simple
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V}
    (h : 7 ≤ Module.finrank K V) :
    ∃ x y : Projectivization (fullGroup O), Subgroup.closure {x,y} = ⊤ := PolarPair.pair h
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {J : Subgroup (V ≃ₗ[K] V)} (r : Classical K V J) (h : 7 ≤ Module.finrank K V) :
    ∃ x y : Derived J, Subgroup.closure {x,y} = ⊤ := r.derived_pair h
example {G : Type v} [Group G] (l : ClassicalFrom 7 G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := l.pair
example {G : Type v} [Group G] (l : LargeClassical G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := l.pair
example {F G : Type v} [Field F] [Finite F] [Group G] [Finite G]
    {C : Hexagon.Coroots (Hexagon.Edge.split F) G} (R : Hexagon.Relations C)
    (s : 2 < Nat.card F) : ExplicitModel G := R.split_explicit s
example {K F G : Type v} [Field F] [Field K] [Algebra F K] [Finite K] [Finite F]
    [Group G] [Finite G] {h : Module.finrank F K = 3}
    {C : Hexagon.Coroots (Hexagon.Edge.cubic h) G} (R : Hexagon.Relations C) :
    ExplicitModel G := R.cubic_explicit
example (p : PairInput.{v}) (G : Type v) [Group G] [Finite G] [IsSimpleGroup G] :
    Diagonal.Nonabelian G → (∀ n, ¬ Factors.Alternating G n) →
      ¬ ExplicitModel G → ¬ Hexagon.Pinned G → ¬ SimplyLaced.Pinned G →
        ¬ MixedPair.Pinned G → ¬ Octagon.Pinned G → ∃ x y : G, Subgroup.closure {x,y} = ⊤ := p G
example {G : Type v} [Group G] [IsSimpleGroup G] (c : ClassicalFrom 0 G)
    (na : Diagonal.Nonabelian G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := c.generators na
example (a : PairInput.{v}) : Factors.PairGeneration.{v} := a.full
example (a : SchreierInput.{v}) : Factors.Schreier.{v} := a.full
example {I : Type u} [Fintype I] [DecidableEq I] (h : 5 ≤ Fintype.card I) :
    ∃ x y : alternatingGroup I, Subgroup.closure {x,y} = ⊤ := AltAction.pair h
example {I : Type u} [Fintype I] [DecidableEq I] (h : 5 ≤ Fintype.card I) :
    derivedSeries (Factors.Out (alternatingGroup I)) 2 = ⊥ := AltAction.series h
example {I : Type u} [Fintype I] [DecidableEq I] (h : 5 ≤ Fintype.card I)
    (ne : Fintype.card I ≠ 6) :
    derivedSeries (Factors.Out (alternatingGroup I)) 1 = ⊥ := AltAction.series_short h ne
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {J : Subgroup (V ≃ₗ[K] V)} (r : QIso.Supplement.Classical K V J)
    (hi : 9 ≤ Module.finrank K V) :
    derivedSeries (Factors.Out (Projectivization J)) 3 = ⊥ := Outer.classical_series r hi
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {J : Subgroup (V ≃ₗ[K] V)} (r : QIso.Supplement.Classical K V J)
    (hi : 5 ≤ Module.finrank K V) :
    derivedSeries (Factors.Out (Projectivization J)) 5 = ⊥ := Outer.classical_five r hi
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (O : Polar.Model K V) (hi : 5 ≤ Module.finrank K V) :
    (Faces.semi O).index ≤ 3 := Faces.index hi O
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (O : Polar.Model K V) (dim : Module.finrank K V = 4)
    (split : LowPolar.SplitCase O) (q : 2 < Nat.card K) :
    (Faces.semi O).index ≤ 2 := by
  simpa only [if_pos dim] using Faces.index_range (O := O) (.inr ⟨dim,split,q⟩)
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (O : Polar.Model K V) (hi : 5 ≤ Module.finrank K V) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤
      3 * (Nat.card Kˣ * Nat.card (fullGroup O)) := Index.from_five O hi
example {K V W : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [AddCommGroup W] [Module K W] [Finite W] {O : Polar.Model K V} {D : Polar.Model K W}
    {G : Type u} [Group G] {C : Recognition.Cover (Recognition.Derived O) G}
    {E : Recognition.Cover (Recognition.Derived D) G}
    {e : Recognition.PolarPoint O ≃ Recognition.PolarPoint D}
    (lo : 5 ≤ Module.finrank K V) (hi : 5 ≤ Module.finrank K W)
    (m : Recognition.Matches (Recognition.polarAction C) (Recognition.polarAction E) e)
    (t : Recognition.Collineation e) :
    ∃ A : Coordinates K V K W, ∀ x, x ≠ 0 → Recognition.Singular O x →
      AffinePolar.Link e x (A.e x) := AffinePolar.matched (.inl lo) (.inl hi) (.inl lo) m t
example (p : ℕ) [Fact p.Prime] (two : Factors.PairGeneration.{v}) (rest : RepresentationInput.{v} p) :
    SmallIndexBound.{v} p := small_index p two rest
example (p : ℕ) (old : NonalternatingInput.{v} p) : RepresentationInput.{v} p := old.restrict
example (p : ℕ) (rest : LinearOrderInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V)
    (alt : ∀ l, ¬ Factors.Alternating (G ⧸ Subgroup.center G) l)
    (src : ¬ SLImage (G ⧸ Subgroup.center G))
    (large : ¬ LargeClassical (G ⧸ Subgroup.center G))
    (test : ¬ OrderTest (G ⧸ Subgroup.center G)) : Nat.card G ≤ Nat.card V ^ 19 :=
  rest G D V ρ q faith lin d dim alt src large test
example (p : ℕ) (rest : AutOrderInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 40 ≤ Module.finrank D V)
    (alt : ∀ l, ¬ Factors.Alternating (G ⧸ Subgroup.center G) l)
    (large : ¬ ExplicitModel (G ⧸ Subgroup.center G))
    (test : letI := q.simple; ¬ Threshold.Test (G ⧸ Subgroup.center G)) :
    Nat.card (MulAut (G ⧸ Subgroup.center G)) * Nat.card Dˣ ≤ Nat.card V ^ 40 :=
  rest G D V ρ q faith lin d dim alt large test
example (p : ℕ) (rest : RepresentationInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (alt : ∀ l, ¬ Factors.Alternating (G ⧸ Subgroup.center G) l)
    (src : ¬ LinearImage (G ⧸ Subgroup.center G))
    (large : ¬ LargeClassical (G ⧸ Subgroup.center G)) : ExtendedNatural p D ρ lin :=
  rest G D V ρ q faith lin d dim order alt src large
example (p : ℕ) [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    {K W : Type v} [Field K] [Finite K] [AddCommGroup W] [Module K W] [Finite W]
    {O : Polar.Model K W} (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (hi : 35 < Module.finrank K W) (big : Nat.card V ^ 19 < Nat.card G)
    (a : (G ⧸ Subgroup.center G) ≃* Projectivization (fullGroup O)) :
    CharP K p ∧ ∃ (f : G ≃* Recognition.Derived O) (e : W ≃+ V) (σ : K ≃+* D),
      (∀ g, a (QuotientGroup.mk' (Subgroup.center G) g) = PolarModel.project O (f g)) ∧
      (∀ g x, e ((f g).val x) = ρ g (e x)) ∧ ∀ c x, e (c • x) = σ c • e x :=
  PolarModel.large_polar p q faith lin d hi big a
example (p : ℕ) [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (c : LargeClassical (G ⧸ Subgroup.center G)) : ExtendedNatural p D ρ lin :=
  c.representation q faith lin d dim order
example (p : ℕ) [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (src : LinearImage (G ⧸ Subgroup.center G)) :
    (LinearModel.linear ρ lin).range = LinearEquiv.det.ker :=
  LinearModel.large_linear p q faith lin d dim order src
example (p : ℕ) (base : SmallBaseInput.{v} p) : NonalternatingInput.{v} p := base.restrict
example {G D V : Type v} [Group G] [Field D] [Finite D] [AddCommGroup V] [Module D V]
    [Finite V] [Nontrivial V] {ρ : G →* AddAut V} (q : Moving.Quasi G)
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    {l : ℕ} (a : Factors.Alternating (G ⧸ Subgroup.center G) l) :
    Subgroup.center G = ⊥ ∧ PermutationConstituent D ρ :=
  Alternating.large_deleted q faith lin d dim order a
end

/-- A dependency check on elaborated declarations. For a result we
follow its type and proof. For a search or reader we follow references
in values and stop at theorems, just as in the frozen axis check.
These are static references, including implicit arguments. -/
private def references (items : Std.HashMap Name ConstantInfo)
    (start : Name) (proofs : Bool) : NameSet := Id.run do
  let mut todo := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some decl := items[n]? | continue
    seen := seen.insert n
    let deps := if proofs then decl.getUsedConstantsAsSet else
      match decl with
      | .thmInfo _ => ({} : NameSet)
      | _ => match decl.value? true with
        | none => {}
        | some v => v.getUsedConstantsAsSet
    for m in deps do
      if items.contains m && !seen.contains m then todo := todo.push m
  return seen

private def tableWeightChecks
    (inspect : Name → Bool → List Name → List Name → CommandElabM Unit) :
    CommandElabM Unit := do
  let old := [`QIso.Factors.PrimitiveOrder, `QIso.Factors.PrimitiveSize, `QIso.Overlap.missing,
    `QIso.Factors.PrimitivePrice, `QIso.Factors.table_mass, `QIso.Factors.PairGeneration,
    `QIso.Factors.Schreier, `QIso.Carry.mass, `QIso.Supplement.JointWeight.mass,
    `QIso.Supplement.JointWeight.socle_charge, `QIso.Supplement.SimpleOrders.carry,
    `QIso.Supplement.SimpleOrders.Residual.table]
  let route := [`QIso.Supplement.TableWeight.mass, `QIso.Supplement.TableWeight.product,
    `QIso.Supplement.TableWeight.point, `QIso.Supplement.TableWeight.retained_cost,
    `QIso.Supplement.TableWeight.hidden, `QIso.Supplement.TableWeight.transitive,
    `QIso.Supplement.TableWeight.linear_induction, `QIso.Supplement.TableWeight.joint,
    `QIso.Supplement.TableWeight.missing_cost,
    `QIso.Supplement.TableWeight.cut_value, `QIso.Supplement.TableWeight.full_cut, `QIso.Supplement.TableWeight.cut_sum,
    `QIso.Overlap.left_cost, `QIso.Overlap.right_cost, `QIso.Supplement.TableWeight.average,
    `QIso.Supplement.TableWeight.retained_axis, `QIso.Supplement.TableWeight.three_quarters,
    `QIso.Supplement.TableWeight.under_lift, `QIso.Supplement.TableWeight.half_axis,
    `QIso.Supplement.TableWeight.socle_price, `QIso.Supplement.TableWeight.letters,
    `QIso.Supplement.TableWeight.short_value, `QIso.Supplement.TableWeight.Pieces.pair,
    `QIso.Supplement.TableWeight.extra_bit, `QIso.Supplement.JointWeight.orbit_product,
    `QIso.Factors.preimage_product]
  let perm := [`QIso.Supplement.TableWeight.close, `QIso.Supplement.TableWeight.primitive_cost, `QIso.Supplement.TableWeight.large_cost,
    `QIso.Supplement.TableWeight.shuffle_cost, `QIso.Supplement.TableWeight.width, `QIso.Supplement.TableWeight.full_many,
    `QIso.Supplement.TableWeight.inner_image, `QIso.Supplement.TableWeight.regular_cost]
  let three := [`QIso.Supplement.TableWeight.PrimitiveThree, `QIso.Supplement.TableWeight.PrimitiveThree.costs,
    `QIso.Supplement.TableWeight.primitive, `QIso.Supplement.TableWeight.numerical, `QIso.Supplement.TableWeight.irreducible,
    `QIso.Factors.PrimitiveLinear]
  let outer := [`QIso.Supplement.JointWeight.OuterOrder, `QIso.Supplement.TableWeight.outer_costs, `QIso.Supplement.TableWeight.full_price]
  let quartic := [`QIso.Supplement.Index.generator_log, `QIso.Supplement.Index.total,
    `QIso.Supplement.Matrix.Frame.Projection.abelian_field, `QIso.Supplement.Matrix.Frame.Projection.piece_three,
    `QIso.Supplement.Matrix.Frame.Projection.width_three, `QIso.Supplement.Matrix.Frame.Projection.centralizer_room,
    `QIso.Supplement.TableWeight.copy_degree, `QIso.Supplement.TableWeight.orbit_degree,
    `QIso.Supplement.TableWeight.simple_centralizer, `QIso.Supplement.TableWeight.block_degree,
    `QIso.Supplement.Restrict.sizes, `QIso.Supplement.Restrict.faithful]
  let direct := quartic ++ [`QIso.Supplement.TableWeight.tiny_space,
    `QIso.Supplement.JointWeight.OuterMass, `QIso.Supplement.TableWeight.bare_costs, `QIso.Supplement.TableWeight.bare_price,
    `QIso.Supplement.TableWeight.small_space, `QIso.Supplement.TableWeight.elementary_price, `QIso.Supplement.TableWeight.fourth, `QIso.Supplement.TableWeight.large_section_cost,
    `QIso.Supplement.TableWeight.onSimple, `QIso.Supplement.TableWeight.quotient_kernel, `QIso.Supplement.TableWeight.contains_inner,
    `QIso.Supplement.Threshold.faithful, `QIso.Supplement.Matrix.Frame.quarter, `QIso.Supplement.Matrix.Frame.Projection.large_simple_at,
    `QIso.Supplement.Index.many_small, `QIso.Supplement.Index.many_large, `QIso.Supplement.Index.log_small, `QIso.Supplement.Index.log_large,
    `QIso.Supplement.Index.chain, `QIso.Supplement.Matrix.Frame.Projection.action_bound, `QIso.Supplement.Matrix.Frame.Projection.piece_labels]
  let excluded := three ++ outer ++ old ++ [`QIso.Tensor.Problem.ClassicalFacts,
    `QIso.Tensor.Problem.NaturalAction.PrimitiveLaw, `QIso.Supplement.PrimitiveLaw,
    `QIso.Supplement.SimpleOrderInput, `QIso.Supplement.SimpleOrders.Residual, `QIso.Supplement.SimpleOrders.Seven,
    `QIso.Supplement.primitive_of_test, `QIso.Supplement.projective_law, `QIso.Supplement.Matrix.Frame.force_section,
    `QIso.Supplement.StandardSocles.MinimalBase, `QIso.Supplement.StandardSocles.UniformOuter]
  inspect `QIso.Supplement.TableWeight.primitive_index true (quartic ++ [
    `QIso.Supplement.TableWeight.index_square, `QIso.Factors.central_degree,
    `QIso.Supplement.Matrix.Frame.quarter, `QIso.Supplement.Matrix.Frame.twist_budget,
    `QIso.Supplement.JointWeight.OuterOrder,
    `QIso.Supplement.Threshold.ambient, `QIso.Supplement.Threshold.faithful])
    (three ++ old ++ [`QIso.Supplement.SimpleOrders.Residual,
      `QIso.Supplement.Matrix.Frame.force_section, `QIso.Supplement.primitive_of_test])
  inspect `QIso.Supplement.TableWeight.of_three true (route ++ three) (outer ++ old)
  inspect `QIso.Supplement.TableWeight.outer_costs true (perm ++ outer) (three ++ old)
  inspect `QIso.Supplement.TableWeight.bound true (route ++ perm ++ direct)
    (`QIso.Supplement.SimpleOrders.LogSquare :: excluded)
  inspect `QIso.Supplement.TableWeight.latin true (route ++ perm ++ direct ++ [
    `QIso.Supplement.TableWeight.paratopisms, `QIso.Supplement.TableWeight.autotopisms, `QIso.Factors.roles_free]) excluded
  inspect `QIso.Supplement.TableWeight.carry true (route ++ perm ++ direct ++ [
    `QIso.Supplement.SimpleOrders.LogSquare, `QIso.Supplement.SimpleOrders.h29, `QIso.Supplement.TableWeight.capped,
    `QIso.Carry.kernelAction]) excluded
  let groups := [`QIso.Supplement.StandardSocles.Standard, `QIso.Supplement.StandardSocles.Row, `QIso.Supplement.StandardSocles.Row.source,
    `QIso.Supplement.StandardSocles.special, `QIso.Supplement.StandardSocles.derived_special, `QIso.Supplement.StandardSocles.restrict_image,
    `QIso.Supplement.StandardSocles.scalar_kernel, `QIso.Supplement.StandardSocles.image_derived, `QIso.Supplement.StandardSocles.derived_quotient,
    `QIso.Supplement.SimpleOrders.matrix_iff, `QIso.Supplement.SimpleOrders.odd_derived]
  inspect `QIso.Supplement.StandardSocles.Orders.residual true (groups ++ [
    `QIso.Supplement.StandardSocles.Orders.nonclassical, `QIso.Supplement.SimpleOrders.Nonclassical.residual])
    [`QIso.Supplement.StandardSocles.MinimalBase, `QIso.Supplement.StandardSocles.UniformOuter, `QIso.Supplement.SimpleOrders.Seven]
  inspect `QIso.Supplement.StandardSocles.MinimalBase.orders true [
    `QIso.Supplement.StandardSocles.MinimalBase.power, `QIso.Supplement.StandardSocles.least, `QIso.Supplement.StandardSocles.primitive, `QIso.Supplement.StandardSocles.OutsideOuter,
    `QIso.Supplement.SimpleOrders.of_short_base]
    [`QIso.Supplement.StandardSocles.UniformOuter, `QIso.Supplement.SimpleOrders.Seven, `QIso.Supplement.JointWeight.OuterOrder]
  inspect `QIso.Supplement.SimpleOrders.Residual.table true [`QIso.Supplement.SimpleOrders.mass]
    [`QIso.Supplement.TableWeight.mass, `QIso.Supplement.TableWeight.PrimitiveThree]
  inspect `QIso.Supplement.Inputs.finiteColors true [`QIso.Carry.mass]
    [`QIso.Supplement.TableWeight.mass, `QIso.Supplement.TableWeight.PrimitiveThree]
  let gate := [`QIso.Supplement.QuotientGate.probe, `QIso.NormalGate.defects,
    `QIso.NormalGate.residual, `QIso.NormalList.compute, `QIso.NormalList.halt,
    `QIso.Supplement.QuotientGate.test, `QIso.Isolation.sweep, `QIso.Short.select,
    `QIso.Schreier.raw, `QIso.Schreier.tour]
  let banned := [`QIso.NormalGate.check, `QIso.NormalGate.trial,
    `QIso.NormalGate.restriction, `QIso.Factors.PairGeneration]
  inspect `QIso.Supplement.QuotientGate.scan false gate
    (banned ++ [`QIso.NormalGate.Restriction, `QIso.Supplement.JointWeight.by_order,
      `QIso.Supplement.QuotientGate.recognizes])
  inspect `QIso.Supplement.QuotientGate.restriction true (gate ++
    [`QIso.Supplement.QuotientGate.derived_image, `QIso.Supplement.QuotientGate.soluble_image,
     `QIso.Supplement.QuotientGate.project, `QIso.Supplement.QuotientGate.recognizes,
     `QIso.Supplement.QuotientGate.scan, `QIso.Supplement.QuotientGate.projected,
     `QIso.Supplement.QuotientGate.transversal, `QIso.Supplement.QuotientGate.traffic,
     `QIso.Supplement.QuotientGate.uniform, `QIso.Supplement.QuotientGate.individual,
     `QIso.Supplement.JointWeight.by_order, `QIso.NormalGate.result, `QIso.NormalGate.uniform,
     `QIso.Sims.decides, `QIso.Sims.Base.room, `QIso.Schreier.actual_queries]) banned
  let structural := [`QIso.Supplement.TableWeight.elementary_section,
    `QIso.Supplement.Matrix.Frame.quarter, `QIso.Supplement.Matrix.Frame.twist_budget,
    `QIso.Supplement.TableWeight.insoluble,
    `QIso.Supplement.TableWeight.primitive_four, `QIso.Supplement.TableWeight.block_budget,
    `QIso.Supplement.TableWeight.close_if, `QIso.Supplement.TableWeight.order_or_nonregular,
    `QIso.Supplement.TableWeight.soluble_permutation, `QIso.Supplement.TableWeight.regular_cost,
    `QIso.Soluble.aut_rough]
  let noOrders := excluded ++ [`QIso.Supplement.JointWeight.OuterMass,
    `QIso.Supplement.TableWeight.fourth, `QIso.Supplement.TableWeight.elementary_price,
    `QIso.Supplement.TableWeight.large_section_cost, `QIso.Supplement.TableWeight.primitive_cost,
    `QIso.Supplement.TableWeight.primitive_index, `QIso.Supplement.TableWeight.bound]
  inspect `QIso.Supplement.TableWeight.soluble_five true structural noOrders
  inspect `QIso.Supplement.TableWeight.affine_six true (structural ++
    [`QIso.Supplement.TableWeight.soluble_five, `QIso.Soluble.minimal_abelian,
     `QIso.Soluble.central_size, `QIso.Soluble.normal_size]) noOrders
private def dimensionChecks
    (inspect : Name → Bool → List Name → List Name → CommandElabM Unit) :
    CommandElabM Unit := do
  let quartic := [`QIso.Supplement.MixedDimension.Quartic.add,
    `QIso.Supplement.MixedDimension.chief_price, `QIso.Supplement.TableWeight.soluble_four,
    `QIso.Supplement.TableWeight.primitive_four, `QIso.Supplement.TableWeight.soluble_permutation]
  inspect `QIso.Supplement.Index.abelian_tensor true
    [`QIso.Supplement.Index.abelian_component]
    [`QIso.Supplement.Index.generator_log, `QIso.Supplement.SimpleOrders.Residual]
  inspect `QIso.Supplement.TableWeight.soluble_four true
    [`QIso.Supplement.TableWeight.block_budget, `QIso.Supplement.TableWeight.elementary_section]
    [`QIso.Factors.PrimitiveOrder, `QIso.Factors.PrimitiveSize, `QIso.Factors.Schreier,
     `QIso.Supplement.JointWeight.OuterMass, `QIso.Supplement.SimpleOrders.Residual]
  let power := quartic ++ [`QIso.Supplement.MixedDimension.schedule, `QIso.Supplement.MixedDimension.restarts,
    `QIso.Supplement.MixedDimension.pass, `QIso.Supplement.MixedDimension.stopped,
    `QIso.Supplement.MixedDimension.end_size, `QIso.Supplement.MixedDimension.separated,
     `QIso.Supplement.TableWeight.affine_five, `QIso.Supplement.Matrix.Frame.twist_budget,
    `QIso.Supplement.MixedDimension.execute, `QIso.Soluble.Search.search]
  let newPlan := [`QIso.Supplement.MixedDimension.mixed, `QIso.Supplement.MixedDimension.step,
    `QIso.Supplement.MixedDimension.suite, `QIso.Supplement.MixedDimension.divide,
    `QIso.Supplement.MixedDimension.finish, `QIso.Supplement.MixedDimension.permute]
  let existing := [`QIso.Mixed.mixed, `QIso.MatrixCost.replay,
    `QIso.Supplement.Requests.replay, `QIso.Supplement.Requests.tour_bound,
    `QIso.Supplement.Requests.terminal, `QIso.Supplement.Requests.cut,
    `QIso.Supplement.Requests.permuted, `QIso.Supplement.Requests.descend]
  inspect `QIso.Supplement.MixedDimension.complete true (power ++ newPlan)
    [`QIso.Mixed.mixed, `QIso.Supplement.MixedDimension.agrees]
  inspect `QIso.Supplement.MixedDimension.agrees true (newPlan ++ [`QIso.Mixed.mixed]) []
  inspect `QIso.Supplement.MixedDimension.original_bound true
    (newPlan ++ [`QIso.Supplement.MixedDimension.reserve]) []
  inspect `QIso.Supplement.Requests.measured true
    (power ++ existing ++ [`QIso.Supplement.MixedDimension.dim_eq]) newPlan
  let layers := [`QIso.Supplement.LayerRequests.digit, `QIso.Supplement.LayerRequests.menu,
    `QIso.Supplement.LayerRequests.missing, `QIso.Supplement.LayerRequests.active,
    `QIso.Supplement.LayerRequests.remaining, `QIso.Supplement.LayerRequests.soluble,
    `QIso.Supplement.LayerRequests.reps, `QIso.Supplement.LayerRequests.first,
    `QIso.Supplement.DigitRequests.zeros, `QIso.Supplement.DigitRequests.schedule,
    `QIso.Supplement.DigitRequests.branch_bound, `QIso.Supplement.DigitRequests.prefix_bound,
    `QIso.LayerBill.perDigit, `QIso.MatrixCost.matched, `QIso.LayerBill.inside]
  let outer := [`QIso.DigitTrace.actual, `QIso.Supplement.DigitRequests.original,
    `QIso.Supplement.DigitRequests.batch_bound]
  let scaled := [`QIso.Supplement.DigitRequests.Bound.totals,
    `QIso.Supplement.DigitRequests.accumulated, `QIso.Supplement.DigitRequests.slack,
    `QIso.Supplement.DigitRequests.translate, `QIso.AxisPlan.at_order]
  let coarse := [`QIso.DigitTrace.nested_at_order, `QIso.ShearBill.at_order,
    `QIso.DigitTrace.Log.factor, `QIso.ShearBill.numeric]
  inspect `QIso.Supplement.DigitRequests.requests true (layers ++ outer ++ existing)
    (coarse ++ newPlan)
  inspect `QIso.Supplement.DigitRequests.at_order true (layers ++ outer ++ scaled)
    (coarse ++ newPlan)
  let joint := [`QIso.Supplement.ShearRequests.projection,
    `QIso.Supplement.ShearRequests.partition, `QIso.Supplement.ShearRequests.Split.total,
    `QIso.Supplement.ShearRequests.internal, `QIso.Supplement.DigitRequests.at_order,
    `QIso.Supplement.DigitRequests.Outer, `QIso.Supplement.ShearRequests.Comparison]
  inspect `QIso.Supplement.ShearRequests.projection true
    [`QIso.Supplement.ShearRequests.partition, `QIso.ShearBill.joined, `QIso.DigitTrace.inspect]
    (coarse ++ newPlan ++ [`QIso.Factors.PrimitiveSize, `QIso.Supplement.SimpleOrders.Residual])
  inspect `QIso.Supplement.ShearRequests.at_order true (joint ++ outer ++ layers ++ power ++ existing ++ scaled ++
    [`QIso.ShearBill.replay, `QIso.Supplement.ShearRequests.replay_bound,
     `QIso.Supplement.ShearRequests.priced_bound, `QIso.Supplement.ShearRequests.series_bound,
     `QIso.Supplement.ShearRequests.tree_bound, `QIso.Supplement.ShearRequests.walk_bound,
     `QIso.Supplement.ShearRequests.slots, `QIso.Supplement.ShearRequests.precise])
    (coarse ++ newPlan)

private def simpleOrderChecks
    (inspect : Name → Bool → List Name → List Name → CommandElabM Unit) :
    CommandElabM Unit := do
  let old := [`QIso.Supplement.BaseInput, `QIso.Supplement.OrderInput,
    `QIso.Supplement.PairInput, `QIso.Supplement.SchreierInput,
    `QIso.Factors.PairGeneration, `QIso.Factors.Schreier, `QIso.Supplement.ComponentInput,
    `QIso.Factors.PrimitiveSize, `QIso.Factors.PrimitiveSize.price,
    `QIso.Factors.square_cost, `QIso.Factors.h29, `QIso.Carry.mass, `QIso.Factors.table_mass,
    `QIso.Factors.kernel_mass, `QIso.NormalGate.restriction,
    `QIso.Supplement.JointWeight.restriction, `QIso.Supplement.JointWeight.OuterMass,
    `QIso.Supplement.JointWeight.carry]
  let previous := [`QIso.Supplement.RemainingBases, `QIso.Supplement.JointWeight.RemainingOuter]
  let separate := [`QIso.Supplement.JointWeight.OuterOrder, `QIso.Supplement.SimpleOrders.Seven,
    `QIso.Supplement.SimpleOrders.Nonclassical]
  let charges := [`QIso.Supplement.JointWeight.Choices, `QIso.Supplement.JointWeight.of_choices,
    `QIso.Supplement.JointWeight.socle_charge, `QIso.Supplement.JointWeight.product,
    `QIso.Supplement.JointWeight.orbit_product, `QIso.Supplement.JointWeight.average]
  let ban := old ++ previous ++ separate ++ [`QIso.Supplement.JointWeight.AutSquare]
  let odd := [`QIso.Supplement.SimpleOrders.matrix_iff,
    `QIso.Supplement.SimpleOrders.MatrixSource, `QIso.Supplement.SimpleOrders.matrix,
    `QIso.Supplement.central_kernel, `QIso.Supplement.centralQuotient,
    `QIso.Supplement.SimpleOrders.odd_derived, `QIso.Supplement.OddForm.image_derived,
    `QIso.Supplement.OddForm.faithful, `QIso.Supplement.OddForm.lifts]
  inspect `QIso.Supplement.SimpleOrders.matrix_iff true odd ban
  inspect `QIso.Supplement.SimpleOrders.of_scalars true [
    `QIso.Supplement.SimpleOrders.MatrixSource, `QIso.Supplement.MatrixModel] ban
  inspect `QIso.Supplement.SimpleOrders.Seven.nonclassical true (odd ++ separate ++ [
    `QIso.Supplement.Bases.minimal, `QIso.Supplement.SimpleOrders.of_short_base,
    `QIso.Supplement.Bases.HasBase.order]) (old ++ previous)
  inspect `QIso.Supplement.SimpleOrders.of_one_action true [
    `QIso.Supplement.SimpleOrders.Bound, `QIso.Supplement.Bases.HasBase.order] ban
  inspect `QIso.Supplement.SimpleOrders.residual_of_previous true (previous ++ [
    `QIso.Supplement.SimpleOrders.of_minimum, `QIso.Supplement.SimpleOrders.eighth,
    `QIso.Supplement.Bases.OnCosets.minimum, `QIso.Supplement.JointWeight.RemainingOuter.square])
    (old ++ separate)
  inspect `QIso.Supplement.SimpleOrders.Residual.laws true [
    `QIso.Supplement.SimpleOrders.Bound, `QIso.Supplement.SimpleOrders.Supported,
    `QIso.Supplement.SimpleOrders.Residual.test, `QIso.Supplement.SimpleOrders.Bound.test,
    `QIso.Supplement.primitive_of_test, `QIso.Supplement.homothetic_descent,
    `QIso.Supplement.projective_law, `QIso.Supplement.SimpleOrders.Residual.local_bound,
    `QIso.Supplement.ExplicitModel.local_bound, `QIso.Supplement.SimpleOrders.Bound.local_bound,
    `QIso.Supplement.Fusion.Power.component, `QIso.Supplement.SimpleOrders.Local.price,
    `QIso.Supplement.SimpleOrders.Local.simple, `QIso.Supplement.SimpleOrders.five_logs,
    `QIso.Supplement.SimpleOrders.product_price, `QIso.Supplement.SimpleOrders.nonalternating,
    `QIso.Supplement.SimpleOrders.Residual.automorphisms,
    `QIso.Supplement.SimpleOrders.Residual.choices, `QIso.Supplement.SimpleOrders.outer_cost,
    `QIso.Supplement.SimpleOrders.known_choice, `QIso.Supplement.JointWeight.Direct.square,
    `QIso.Supplement.JointWeight.Direct.soluble] ban
  inspect `QIso.Supplement.SimpleOrders.Residual.table true charges ban
  inspect `QIso.Supplement.SimpleOrders.carry true (charges ++ [
    `QIso.Supplement.SimpleOrders.h29, `QIso.Supplement.SimpleOrders.conversion,
    `QIso.Supplement.SimpleOrders.simple_conversion, `QIso.Supplement.SimpleOrders.allowance])
    (`QIso.Supplement.SimpleOrders.Residual :: ban)
  inspect `QIso.Supplement.SimpleOrders.Residual.restriction true [
    `QIso.Supplement.JointWeight.by_order, `QIso.Supplement.JointWeight.AutBound,
    `QIso.Supplement.JointWeight.socle_automorphisms, `QIso.NormalGate.detected] ban
  inspect `QIso.Supplement.Inputs.finiteColors true [`QIso.Factors.PrimitiveSize,
    `QIso.Factors.PrimitiveSize.price, `QIso.Factors.h29] [
    `QIso.Supplement.SimpleOrders.Residual, `QIso.Supplement.SimpleOrders.Local.price,
    `QIso.Supplement.SimpleOrders.carry]
private def jointChecks
    (inspect : Name → Bool → List Name → List Name → CommandElabM Unit) :
    CommandElabM Unit := do
  let old := [`QIso.Factors.PairGeneration, `QIso.Factors.Schreier,
    `QIso.Supplement.PairInput, `QIso.Supplement.SchreierInput,
    `QIso.Supplement.BaseInput, `QIso.Factors.table_mass, `QIso.Factors.kernel_mass,
    `QIso.Carry.mass, `QIso.NormalGate.restriction, `QIso.Factors.soluble_cut,
    `QIso.FibreNode.route, `QIso.FibreNode.pin, `QIso.FibreNode.pair, `QIso.FibreNode.testPair]
  let bounds := [`QIso.Supplement.JointWeight.OuterOrder, `QIso.Supplement.JointWeight.RemainingOuter,
    `QIso.Supplement.RemainingBases, `QIso.Supplement.JointWeight.facts]
  inspect `QIso.Supplement.JointWeight.facts true [
    `QIso.Supplement.Panels.Covered.square, `QIso.Supplement.Panels.Covered.solvable,
    `QIso.Supplement.JointWeight.Direct.square, `QIso.Supplement.JointWeight.Direct.soluble,
    `QIso.Supplement.JointWeight.RemainingOuter.square, `QIso.Supplement.JointWeight.RemainingOuter.mass,
    `QIso.Supplement.JointWeight.square_of_order, `QIso.Supplement.RemainingBases.test_of_bound,
    `QIso.Supplement.RemainingBases.order, `QIso.Supplement.primitive_of_test,
    `QIso.Supplement.homothetic_descent, `QIso.Supplement.projective_law]
    (`QIso.Supplement.JointWeight.OuterOrder :: old)
  let mass := [`QIso.Supplement.JointWeight.OuterMass, `QIso.Supplement.JointWeight.table,
    `QIso.Supplement.JointWeight.block, `QIso.Supplement.JointWeight.long,
    `QIso.Supplement.JointWeight.short, `QIso.Supplement.JointWeight.gap,
    `QIso.Supplement.JointWeight.alternating_degree, `QIso.Supplement.JointWeight.small_outer,
    `QIso.Supplement.JointWeight.socle_charge, `QIso.Supplement.JointWeight.coordinates,
    `QIso.Supplement.JointWeight.outer, `QIso.Factors.preimage_product, `QIso.Supplement.JointWeight.product,
    `QIso.Supplement.JointWeight.average, `QIso.Supplement.JointWeight.orbit_product,
    `QIso.Supplement.JointWeight.retained_in_orbit]
  let noSquare := [`QIso.Supplement.JointWeight.AutSquare, `QIso.Overlap.simple_product,
    `QIso.Overlap.point_cost, `QIso.Overlap.Axes.retained_cost] ++ old ++ bounds
  inspect `QIso.Supplement.JointWeight.mass true mass noSquare
  inspect `QIso.Supplement.JointWeight.paratopisms true mass noSquare
  inspect `QIso.Supplement.JointWeight.carry true (mass ++ [
    `QIso.Supplement.JointWeight.kernel, `QIso.Supplement.JointWeight.constant_le]) noSquare
  let noMass := `QIso.Supplement.JointWeight.OuterMass :: old ++ bounds
  inspect `QIso.Supplement.JointWeight.restriction true [
    `QIso.Supplement.JointWeight.AutSquare, `QIso.Supplement.JointWeight.fixed,
    `QIso.Supplement.JointWeight.socle_automorphisms, `QIso.NormalGate.detected] noMass
  let noOrder := `QIso.Supplement.JointWeight.AutSquare :: noMass
  inspect `QIso.Supplement.OrbitLabels.route true [
    `QIso.Supplement.OrbitLabels.from_batches, `QIso.Supplement.OrbitLabels.packed,
    `QIso.Supplement.OrbitLabels.detects, `QIso.Supplement.OrbitLabels.fixes,
    `QIso.Supplement.OrbitLabels.same_mark, `QIso.Supplement.OrbitLabels.conjugates,
    `QIso.Supplement.OrbitLabels.number, `QIso.Supplement.OrbitLabels.generate,
    `QIso.Supplement.OrbitLabels.room, `QIso.FibreNode.positions, `QIso.FibrePin.marked,
    `QIso.FibrePin.off_iff, `QIso.FibreAction.fill] noOrder
  inspect `QIso.Supplement.OrbitLabels.small true [
    `QIso.Supplement.OrbitLabels.places, `QIso.Supplement.OrbitLabels.width,
    `QIso.Supplement.OrbitLabels.length_bound] noOrder
  inspect `QIso.Supplement.OrbitLabels.scans true [`QIso.FibreAction.fill_bound,
    `QIso.FibreAction.lookup_bound, `QIso.FibreAction.filled] noOrder
  inspect `QIso.Supplement.Inputs.finiteColors true [
    `QIso.Factors.PairGeneration, `QIso.Factors.Schreier,
    `QIso.Carry.mass, `QIso.NormalGate.restriction, `QIso.FibreNode.route] [
    `QIso.Supplement.JointWeight.RemainingOuter, `QIso.Supplement.JointWeight.OuterOrder,
    `QIso.Supplement.JointWeight.AutSquare, `QIso.Supplement.JointWeight.OuterMass,
    `QIso.Supplement.OrbitLabels.route]
namespace WittPaths

private def smallDesigns : List Name := [
  `QIso.Supplement.Witt.Model.actions, `QIso.Supplement.Witt.LittlePresented.action,
  `QIso.Supplement.Witt.PreservesLittle.eleven, `QIso.Supplement.Witt.PreservesLittle.twelve,
  `QIso.Supplement.Witt.PreservesLittle.order, `QIso.Supplement.Witt.no_extra,
  `QIso.Supplement.Witt.PreservesLittle.multiplier, `QIso.Supplement.Witt.PreservesLittle.kernel,
  `QIso.Supplement.Witt.PreservesLittle.free, `QIso.Supplement.Witt.PreservesLittle.partners,
  `QIso.Supplement.Witt.Little.complete, `QIso.Supplement.Witt.Little.new_point,
  `QIso.Supplement.Witt.Little.last_fixed, `QIso.Supplement.Witt.EvenAction.moves,
  `QIso.Supplement.Witt.Signed.even, `QIso.Supplement.Witt.long_normalizer]

private def smallPair : List Name := [
  `QIso.Supplement.Witt.Eleven.pair, `QIso.Supplement.Witt.Eleven.generate,
  `QIso.Supplement.Witt.Eleven.order_eight_full, `QIso.Supplement.Witt.retain_eleven,
  `QIso.Supplement.Witt.no_binary, `QIso.Supplement.Witt.singleton_at,
  `QIso.Supplement.Witt.Eleven.signed, `QIso.Supplement.Witt.Eleven.eight,
  `QIso.Supplement.Witt.Eleven.transposition, `QIso.Supplement.Witt.Eleven.few_involutions,
  `QIso.Supplement.Witt.Eleven.flip_squared, `QIso.Supplement.Witt.sign_four,
  `QIso.Supplement.Witt.square_bound, `QIso.Supplement.Witt.coset_inverts,
  `QIso.Supplement.Witt.Twelve.pair, `QIso.Supplement.Witt.Twelve.moves,
  `QIso.Supplement.Witt.Twelve.full, `QIso.Supplement.Witt.Twelve.derived,
  `QIso.Supplement.Witt.faithful_remainder]

private def smallAut : List Name := [
  `QIso.Supplement.Witt.Eleven.aut_dvd, `QIso.Supplement.Witt.Eleven.recognized,
  `QIso.Supplement.Witt.no_stabilizer_index, `QIso.Supplement.Witt.Twelve.aut_dvd,
  `QIso.Supplement.Witt.Twelve.normalizer, `QIso.Supplement.Witt.Twelve.two,
  `QIso.Supplement.Witt.Twelve.determined, `QIso.Supplement.Witt.Twelve.same_record,
  `QIso.Supplement.Witt.shared, `QIso.Supplement.Witt.Twelve.five_fixed,
  `QIso.Supplement.Witt.Eleven.determined, `QIso.Supplement.Witt.Eleven.doubles,
  `QIso.Supplement.Witt.Eleven.centralizer, `QIso.Supplement.Witt.Eleven.five_normalizer,
  `QIso.Supplement.Witt.Eleven.commutes, `QIso.Supplement.Witt.Eleven.square_full,
  `QIso.Supplement.Witt.square_multiple, `QIso.Supplement.Witt.square_normalizes,
  `QIso.Supplement.Witt.as_sylow, `QIso.Supplement.Witt.Origin.normalizes,
  `QIso.Supplement.Witt.Origin.intertwine, `QIso.Supplement.Witt.Origin.injective]
private def plane : List Name := [
  `QIso.Supplement.Witt.Preserves.three, `QIso.Supplement.Witt.multiplier_two,
  `QIso.Supplement.Witt.exclude_small, `QIso.Supplement.Witt.design_once,
  `QIso.Supplement.Witt.Preserves.plane_seven, `QIso.Supplement.Witt.Preserves.plane_eleven,
  `QIso.Supplement.Witt.Preserves.plane_fixed, `QIso.Supplement.Witt.Preserves.odd_normalizer,
  `QIso.Supplement.Witt.Preserves.not_two, `QIso.Supplement.Witt.Octads.avoid,
  `QIso.Supplement.Witt.Octads.even_meet, `QIso.Supplement.Witt.stable_dvd,
  `QIso.Supplement.Witt.no_centralizer, `QIso.Supplement.Witt.fixed_of_triples,
  `QIso.Supplement.Witt.unchanged]

private def designs : List Name := smallDesigns ++ plane ++ [
  `QIso.Supplement.Witt.Presented.action, `QIso.Supplement.Witt.Preserves.five,
  `QIso.Supplement.Witt.Preserves.four, `QIso.Supplement.Witt.Preserves.multiplier,
  `QIso.Supplement.Witt.Preserves.multiple, `QIso.Supplement.Witt.price,
  `QIso.Supplement.Witt.narrow, `QIso.Supplement.Witt.Preserves.restrict,
  `QIso.Supplement.Witt.Preserves.kernel, `QIso.Supplement.Witt.Preserves.free,
  `QIso.Supplement.Witt.Octads.separate, `QIso.Supplement.Witt.Octads.meet,
  `QIso.Supplement.Witt.Octads.pencil_bound, `QIso.Supplement.Witt.recover,
  `QIso.Supplement.Witt.recover_index, `QIso.Supplement.Witt.odd_bound,
  `QIso.Supplement.Witt.fixed_bound, `QIso.Supplement.Witt.no_commuting,
  `QIso.Supplement.Witt.even_action]

private def transitiveWitt : List Name := [
  `QIso.Supplement.Witt.Action.full, `QIso.Supplement.Witt.Action.eleven_residue,
  `QIso.Supplement.Witt.Action.large_residue, `QIso.Supplement.Witt.Action.fixed_factor,
  `QIso.Supplement.Witt.Action.norm_eleven, `QIso.Supplement.Witt.Action.norm_large,
  `QIso.Supplement.Witt.Action.inside_large, `QIso.Supplement.Witt.Action.prime_to_large,
  `QIso.Supplement.Witt.Action.fixed_small, `QIso.Supplement.Witt.small_index,
  `QIso.Supplement.Witt.noncentral, `QIso.Supplement.Witt.index_ratio]

private def wittPair : List Name := smallPair ++ designs ++ transitiveWitt ++ [
  `QIso.Supplement.Witt.Model.pair, `QIso.Supplement.Witt.Action.generating,
  `QIso.Supplement.Witt.Action.moving_seven, `QIso.Supplement.Witt.Action.proper,
  `QIso.Supplement.Witt.lonely, `QIso.Supplement.Witt.long_orbit,
  `QIso.Supplement.Witt.Plane.pair, `QIso.Supplement.Witt.Plane.generate,
  `QIso.Supplement.Witt.Plane.full, `QIso.Supplement.Witt.Plane.n7,
  `QIso.Supplement.Witt.Plane.n11, `QIso.Supplement.Witt.matched_normalizer,
  `QIso.Supplement.Witt.inherited]

private def wittAut : List Name := smallAut ++ designs ++ transitiveWitt ++ [
  `QIso.Supplement.Witt.Action.automorphisms, `QIso.Supplement.Witt.Action.recognized,
  `QIso.Supplement.Witt.Action.smaller, `QIso.Supplement.Witt.orbit_mod,
  `QIso.Supplement.Witt.Recognized.intertwine, `QIso.Supplement.Witt.Recognized.injective,
  `QIso.Supplement.Witt.Recognized.aut, `QIso.Supplement.Witt.normalizer23,
  `QIso.Supplement.Witt.sylow_bound, `QIso.Supplement.Witt.sylow_stable,
  `QIso.Supplement.Witt.Plane.out_dvd, `QIso.Supplement.Witt.Plane.recognized,
  `QIso.Supplement.Witt.Plane.no_seven, `QIso.Supplement.Witt.prime_complement,
  `QIso.Supplement.Witt.Recognized.divisor]

private def wittOut : List Name := wittAut ++ [
  `QIso.Supplement.Witt.Eleven.outer, `QIso.Supplement.Witt.Twelve.outer,
  `QIso.Supplement.Witt.Twelve.out_dvd, `QIso.Supplement.Witt.Twelve.conjugation,
  `QIso.Supplement.Witt.soluble_at_four, `QIso.Supplement.Witt.out_from_inner,
  `QIso.Supplement.Witt.Model.outer, `QIso.Supplement.Witt.Recognized.soluble,
  `QIso.Supplement.Witt.Recognized.outer_card,
  `QIso.Supplement.Witt.Plane.outer]

private def wittTest : List Name := wittAut ++ [
  `QIso.Supplement.Witt.Eleven.test, `QIso.Supplement.Witt.Twelve.test,
  `QIso.Supplement.Witt.Eleven.automorphisms, `QIso.Supplement.Witt.Twelve.automorphisms,
  `QIso.Supplement.Witt.small_test,
  `QIso.Supplement.Witt.Model.test, `QIso.Supplement.Witt.Action.test,
  `QIso.Supplement.Witt.Plane.test, `QIso.Supplement.Witt.Plane.automorphisms]

private def wittCost : List Name := wittAut ++ [
  `QIso.Supplement.Witt.Eleven.component, `QIso.Supplement.Witt.Twelve.component,
  `QIso.Supplement.Witt.Eleven.automorphisms, `QIso.Supplement.Witt.Twelve.automorphisms,
  `QIso.Supplement.Witt.small_component,
  `QIso.Supplement.Witt.Model.component, `QIso.Supplement.Witt.Action.component,
  `QIso.Supplement.Witt.cost, `QIso.Supplement.Witt.gap,
  `QIso.Supplement.Witt.fixed_divides, `QIso.Supplement.Witt.fixed_index,
  `QIso.Supplement.Primitive.coset_faithful,
  `QIso.Supplement.Witt.Plane.component, `QIso.Supplement.Witt.Plane.automorphisms,
  `QIso.Supplement.Index.small_action]

private def check (inspect : Name → Bool → List Name → List Name → CommandElabM Unit)
    (legacy external retired : List Name) : CommandElabM Unit := do
  let noWittShortcut := legacy ++ external ++ [
    `QIso.Supplement.ExplicitModel, `QIso.Supplement.Octagon.Covered,
    `QIso.Supplement.TwoLengths.Presented, `QIso.Supplement.Fusion.Power]
  inspect `QIso.Supplement.Witt.Model true [
    `QIso.Supplement.Witt.Presented, `QIso.Supplement.Witt.Action,
    `QIso.Supplement.Witt.Plane,
    `QIso.Supplement.Witt.Preserves, `QIso.Supplement.Witt.Octads,
    `QIso.Supplement.Witt.LittlePresented, `QIso.Supplement.Witt.Eleven,
    `QIso.Supplement.Witt.Twelve, `QIso.Supplement.Witt.PreservesLittle,
    `QIso.Supplement.Witt.Little]
    (noWittShortcut ++ [`QIso.Supplement.Threshold.Test, `QIso.Supplement.Witt.Recognized])
  inspect `QIso.Supplement.Witt.Model.pair true WittPaths.wittPair (noWittShortcut ++ [
    `QIso.Supplement.Witt.Action.recognized, `QIso.Supplement.Witt.Plane.recognized,
    `QIso.Supplement.Witt.Eleven.recognized, `QIso.Supplement.Witt.Twelve.two,
    `QIso.Supplement.Witt.Eleven.doubles, `QIso.Supplement.Witt.Origin.normalizes])
  inspect `QIso.Supplement.Witt.Twelve.pair true [
    `QIso.Supplement.Witt.Eleven.order_eight_full, `QIso.Supplement.Witt.Eleven.eight,
    `QIso.Supplement.Witt.Eleven.signed, `QIso.Supplement.Witt.Twelve.moves]
    (noWittShortcut ++ [`QIso.Supplement.Witt.Eleven.recognized, `QIso.Supplement.Witt.Twelve.two])
  inspect `QIso.Supplement.Witt.Twelve.two true [
    `QIso.Supplement.Witt.Eleven.square_full, `QIso.Supplement.Witt.Eleven.centralizer,
    `QIso.Supplement.Witt.Twelve.same_record]
    (noWittShortcut ++ [`QIso.Supplement.Witt.Twelve.pair, `QIso.Supplement.Witt.Eleven.recognized,
      `QIso.Supplement.Witt.Eleven.eight])
  inspect `QIso.Supplement.Witt.Model.outer true WittPaths.wittOut noWittShortcut
  inspect `QIso.Supplement.Witt.Model.test true WittPaths.wittTest noWittShortcut
  inspect `QIso.Supplement.Witt.Model.component true WittPaths.wittCost noWittShortcut
  inspect `QIso.Supplement.PairInput.full true WittPaths.wittPair retired
  inspect `QIso.Supplement.SchreierInput.full true WittPaths.wittOut retired
  inspect `QIso.Supplement.OrderInput.components true WittPaths.wittCost retired
  inspect `QIso.Supplement.Threshold.choice true WittPaths.wittTest retired

end WittPaths

-- Only the elaboration of this long list of dependency checks needs the larger depth.
set_option maxRecDepth 4096 in
private def paths (items : Std.HashMap Name ConstantInfo) : CommandElabM Unit := do
  let inspect (name : Name) (full : Bool) (need ban : List Name) : CommandElabM Unit := do
    let deps := references items name full
    for ref in need do
      unless deps.contains ref do throwError "{name} has lost the reference to {ref}"
    for ref in ban do
      if deps.contains ref then throwError "{name} refers to {ref}"
    IO.println s!"PATH {name} {deps.toList.length}"
  tableWeightChecks inspect
  dimensionChecks inspect
  simpleOrderChecks inspect
  jointChecks inspect
  let deleted := [`QIso.Supplement.Alternating.quotient_cover,
    `QIso.Supplement.Alternating.augmentation, `QIso.Supplement.Alternating.small_dimension,
    `QIso.Supplement.Alternating.permutation_pair, `QIso.Supplement.Alternating.Cover.block,
    `QIso.Supplement.Alternating.Block.no_pair, `QIso.Supplement.Alternating.Block.transport,
    `QIso.Supplement.Alternating.bound, `QIso.Supplement.Alternating.pair_bound,
    `QIso.Supplement.Alternating.delta_free, `QIso.Supplement.Alternating.prescribe,
    `QIso.Supplement.Alternating.independent, `QIso.Supplement.Alternating.Block.full,
    `QIso.Supplement.Alternating.Block.Apart.local_injective,
    `QIso.Supplement.Alternating.Block.Apart.transfers,
    `QIso.Supplement.Alternating.Block.Apart.injective, `QIso.Supplement.Alternating.Block.Apart.edge,
    `QIso.Supplement.Alternating.Edge.differences,
    `QIso.Supplement.Alternating.Differences.section_of_differences]
  let legacy := [`QIso.Supplement.SmallBaseInput, `QIso.Supplement.SmallBaseInput.restrict,
    `QIso.Supplement.NonalternatingInput, `QIso.Supplement.NonalternatingInput.restrict]
  let other := [`QIso.Supplement.AutOrderInput, `QIso.Supplement.SimpleOrderInput,
    `QIso.Supplement.RepresentationInput, `QIso.Supplement.LinearOrderInput,
    `QIso.Supplement.PairInput, `QIso.Supplement.SchreierInput,
    `QIso.Factors.PairGeneration, `QIso.Factors.Schreier]
  let external := other ++ [`QIso.Supplement.RemainingBases, `QIso.Supplement.BaseInput, `QIso.Supplement.ComponentInput, `QIso.Factors.PrimitiveSize,
    `QIso.Supplement.OrderInput]
  let homothety := [
    `QIso.Supplement.homothetic_descent, `QIso.Supplement.compare_images,
    `QIso.Supplement.RankOneOperators.line, `QIso.Supplement.RankOneOperators.contains,
    `QIso.Supplement.ScalarChart.same_scalars, `QIso.Supplement.ScalarChart.scalar_iff,
    `QIso.Supplement.ScalarChart.transfer_additive, `QIso.Supplement.extension_irreducible,
    `QIso.Supplement.Dense.spans]
  let naturalDescent := `QIso.Supplement.Natural.rank_one_operators :: homothety
  let noProjection := [
    `QIso.Supplement.project_intertwines, `QIso.Supplement.scalar_descent,
    `QIso.Supplement.ScalarChart.detect, `QIso.Supplement.ScalarChart.intertwine]
  inspect `QIso.Supplement.homothetic_descent true homothety (noProjection ++ legacy ++ external)
  inspect `QIso.Supplement.ExtendedNatural.descend true naturalDescent (noProjection ++ legacy ++ external)
  let primitive := [`QIso.Supplement.ComponentInput, `QIso.Supplement.Primitive.regular,
    `QIso.Supplement.Primitive.faithful_conjugation, `QIso.Supplement.Primitive.simple_factor,
    `QIso.Supplement.Primitive.Rows.surjective, `QIso.Supplement.Primitive.Rows.order,
    `QIso.Supplement.Primitive.Rows.detects, `QIso.Supplement.Primitive.Rows.component,
    `QIso.Supplement.Primitive.Rows.same_degree, `QIso.Supplement.Primitive.Rows.diagonal,
    `QIso.Supplement.Primitive.Rows.point_injective, `QIso.Supplement.Primitive.economical,
    `QIso.Supplement.Primitive.Rows.alternate_product, `QIso.Supplement.Primitive.Rows.six_cost,
    `QIso.Supplement.Primitive.pay_component]
  let reverse := [`QIso.Supplement.Primitive.Section.product_small,
    `QIso.Supplement.Primitive.Section.product_large, `QIso.Supplement.Primitive.Square.order,
    `QIso.Supplement.Primitive.Square.left_meets, `QIso.Supplement.Primitive.Square.faithful,
    `QIso.Supplement.Primitive.Square.self_normalizing,
    `QIso.Supplement.Primitive.Square.maximal_stabilizer]
  inspect `QIso.Supplement.ComponentInput.full true primitive
    (legacy ++ other ++ [`QIso.Supplement.ComponentInput.of_full])
  inspect `QIso.Supplement.ComponentInput.of_full true reverse
    (legacy ++ other ++ [`QIso.Supplement.ComponentInput.full])
  inspect `QIso.Supplement.Alternating.large_deleted true deleted (legacy ++ external ++ [
    `QIso.Supplement.ExtendedNatural, `QIso.Supplement.Deletion.Section.model])
  inspect `QIso.Supplement.SmallBaseInput.restrict true
    [`QIso.Supplement.base_bound, `QIso.Supplement.PermutationConstituent.alternating] []
  inspect `QIso.Supplement.NonalternatingInput.restrict true
    [`QIso.Supplement.NonalternatingInput, `QIso.Supplement.Dense.absolute]
    [`QIso.Supplement.SmallBaseInput]
  let linearCase := [`QIso.Supplement.LinearModel.lift_source,
    `QIso.Supplement.LinearModel.lift_sl, `QIso.Steinberg.Cover.sl_closed,
    `QIso.Supplement.Commuting.charge, `QIso.Supplement.Commuting.regular,
    `QIso.Supplement.Commuting.shifted, `QIso.Supplement.Commuting.pairs,
    `QIso.Supplement.LinearModel.rectangle, `QIso.Supplement.LinearModel.defining,
    `QIso.Supplement.LinearModel.torus, `QIso.Supplement.LinearModel.detect,
    `QIso.Supplement.LinearModel.read_inj, `QIso.Supplement.LinearModel.split_bound,
    `QIso.Supplement.Commuting.cubic, `QIso.Supplement.LinearModel.binary_bound,
    `QIso.Supplement.LinearModel.propagate, `QIso.Supplement.LinearModel.vanish,
    `QIso.Supplement.LinearModel.ParallelZero.bracket,
    `QIso.Supplement.LinearModel.back_root, `QIso.Supplement.LinearModel.orient,
    `QIso.Supplement.LinearModel.Column.change, `QIso.Supplement.LinearModel.Column.intertwine,
    `QIso.Supplement.LinearModel.injection, `QIso.Supplement.LinearModel.natural,
    `QIso.Supplement.LinearModel.scalars, `QIso.Supplement.LinearModel.image]
  inspect `QIso.Supplement.LinearModel.large_linear true linearCase (legacy ++ external ++ [
    `QIso.Supplement.ExtendedNatural, `QIso.Supplement.PermutationConstituent,
    `QIso.Supplement.RowIdentification, `QIso.Supplement.MatrixAutomorphismInput])
  let polarCase := [`QIso.Supplement.PolarModel.center_size,
    `QIso.Supplement.PolarModel.center_power, `QIso.Supplement.PolarModel.Cover.lift,
    `QIso.Supplement.PolarModel.Cover.unique, `QIso.Supplement.PolarModel.levi_lift,
    `QIso.Supplement.PolarModel.Matches.visible, `QIso.Supplement.Index.form_order,
    `QIso.Supplement.PolarModel.order, `QIso.Supplement.LinearModel.levi_vanish,
    `QIso.Supplement.LinearModel.rectangle, `QIso.Supplement.LinearModel.defining_of_order,
    `QIso.Supplement.LinearModel.split_data, `QIso.Supplement.LinearModel.single_inj,
    `QIso.Supplement.Commuting.labels, `QIso.Supplement.Toric.Cubes.independent,
    `QIso.Supplement.Toric.Cubes.common, `QIso.Supplement.LinearModel.Levi.cubic,
    `QIso.Supplement.LinearModel.Levi.large_field, `QIso.Supplement.LinearModel.Levi.small_field,
    `QIso.Supplement.Recognition.derived_root, `QIso.Supplement.Recognition.step_quad,
    `QIso.Supplement.PolarModel.Roots.bracket, `QIso.Supplement.PolarModel.Matches.root,
    `QIso.Supplement.PolarModel.propagate, `QIso.Supplement.PolarModel.restriction,
    `QIso.Supplement.PolarModel.Parallel.contract, `QIso.Supplement.PolarModel.Parallel.change,
    `QIso.Supplement.PolarModel.Parallel.action, `QIso.Supplement.PolarModel.Parallel.backward,
    `QIso.Supplement.PolarModel.Parallel.decomposition, `QIso.Supplement.PolarModel.Column.extend,
    `QIso.Supplement.PolarModel.Intertwines.inj, `QIso.Supplement.PolarModel.match_group,
    `QIso.Supplement.PolarModel.natural, `QIso.Supplement.Isometry.perfect,
    `QIso.Supplement.PolarModel.rank_one, `QIso.Supplement.PolarModel.scalar_field]
  inspect `QIso.Supplement.PolarModel.large_polar true polarCase (legacy ++ external ++ [
    `QIso.Supplement.ExtendedNatural, `QIso.Supplement.PermutationConstituent,
    `QIso.Supplement.LinearModel.large_linear, `QIso.Supplement.RowIdentification,
    `QIso.Supplement.MatrixAutomorphismInput])
  let classicalCase := polarCase ++ linearCase ++ [
    `QIso.Supplement.PolarModel.large_polar, `QIso.Supplement.PolarModel.extended,
    `QIso.Supplement.PolarModel.comparison, `QIso.Supplement.PolarModel.chart,
    `QIso.Supplement.Classical.presentation, `QIso.Supplement.LinearImage.model]
  inspect `QIso.Supplement.LargeClassical.representation true classicalCase (legacy ++ external ++ [
    `QIso.Supplement.PermutationConstituent, `QIso.Supplement.RowIdentification,
    `QIso.Supplement.MatrixAutomorphismInput])
  let classification := naturalDescent ++ deleted ++ classicalCase ++ [`QIso.Supplement.LargeClassical.representation,
    `QIso.Supplement.Alternating.large_deleted,
    `QIso.Supplement.large_alternatives, `QIso.Supplement.RepresentationInput,
    `QIso.Supplement.LinearModel.large_linear, `QIso.Supplement.LinearModel.extended,
    `QIso.Supplement.Deletion.Section.model,
    `QIso.Supplement.ExtendedNatural.descend]
  inspect `QIso.Supplement.constituent true (classification ++
    [`QIso.Supplement.large_copy, `QIso.Supplement.high_degree, `QIso.Supplement.Deletion.alt_copy]) legacy
  inspect `QIso.Supplement.Implementer.classified true classification legacy
  let descent := [`QIso.Supplement.Matrix.Frame.Projection.action_bound,
    `QIso.Supplement.Matrix.Frame.Projection.piece_labels, `QIso.Supplement.Matrix.Frame.labels,
    `QIso.Supplement.Matrix.Frame.of_piece, `QIso.Supplement.Matrix.Frame.to_piece,
    `QIso.Supplement.Matrix.inner, `QIso.Supplement.Matrix.intertwiner,
    `QIso.Supplement.Matrix.expansion_bijective, `QIso.Supplement.Matrix.Simple.unit_of_intertwiner,
    `QIso.Supplement.Matrix.Frame.Projection.total_product, `QIso.Supplement.Matrix.Frame.generate]
  inspect `QIso.Supplement.Matrix.Frame.force_section true descent
    (legacy ++ external ++ [`QIso.Supplement.Index.aut_two, `QIso.Supplement.LargeSection.rough])
  let normalizer := classification ++ descent ++ [`QIso.Supplement.LargeSection.rough,
    `QIso.Supplement.Matrix.Frame.force_section,
    `QIso.Supplement.Matrix.Frame.Projection.large_simple_at,
    `QIso.Supplement.LargeSection.cheap, `QIso.Supplement.Implementer.restriction,
    `QIso.Supplement.Implementer.separate, `QIso.Supplement.Implementer.before_classification,
    `QIso.Supplement.Implementer.classified, `QIso.Supplement.Deletion.Model.cyclic,
    `QIso.Supplement.Implementer.transported_scalar, `QIso.Supplement.Implementer.same_values,
    `QIso.Supplement.Isometry.universal_support, `QIso.Supplement.Isometry.derived_count,
    `QIso.Supplement.Isometry.support_bound, `QIso.Factors.PairGeneration]
  let retired := legacy ++ [`QIso.Supplement.OuterIndexInput, `QIso.Supplement.OuterIndexInput.order,
    `QIso.Supplement.Matrix.Frame.Projection.simple_cost]
  inspect `QIso.Supplement.small_index true normalizer (retired ++ [
    `QIso.Supplement.RowIdentification, `QIso.Supplement.MatrixAutomorphismInput,
    `QIso.Supplement.ComponentInput, `QIso.Supplement.OrderInput,
    `QIso.Factors.PrimitiveSize, `QIso.Factors.Schreier])
  let recognition := [`QIso.Supplement.Recognition.identify,
    `QIso.Supplement.Recognition.common_quotient, `QIso.Supplement.Recognition.Local.lift,
    `QIso.Supplement.Recognition.ordinary_minimal, `QIso.Supplement.Recognition.graph_large,
    `QIso.Supplement.Recognition.dual_preserves, `QIso.Supplement.Recognition.exact_part,
    `QIso.Supplement.Recognition.polar_minimal, `QIso.Supplement.Recognition.symmetry_bound,
    `QIso.Supplement.Recognition.derived_root, `QIso.Supplement.Recognition.flag_p,
    `QIso.Supplement.Recognition.after_one, `QIso.Supplement.Recognition.move_extension,
    `QIso.Supplement.Recognition.index_step, `QIso.Supplement.Simplicity.match_space,
    `QIso.Supplement.Recognition.ordinary_ne_polar,
    `QIso.Supplement.Recognition.orth_forward, `QIso.Supplement.Recognition.between_iff,
    `QIso.Supplement.Recognition.tangent, `QIso.Supplement.Recognition.sweep_step,
    `QIso.Supplement.Recognition.Collineation.field, `QIso.Supplement.Recognition.unit_count,
    `QIso.Supplement.Recognition.Collineation.dim, `QIso.Supplement.Recognition.Collineation.half,
    `QIso.Supplement.Recognition.marked_half, `QIso.Supplement.Recognition.unitary_width,
    `QIso.Supplement.Recognition.alternating_width, `QIso.Supplement.Recognition.Collineation.family_eq]
  inspect `QIso.Supplement.recognize_rows true recognition (retired ++ external ++
    [`QIso.Supplement.MatrixAutomorphismInput])
  inspect `QIso.Supplement.Recognition.identify true [`QIso.Supplement.Recognition.common_quotient]
    (external ++ [`QIso.Supplement.SimpleImage, `QIso.Supplement.RowIdentification])
  let affine := [`QIso.Supplement.AffinePolar.matched, `QIso.Supplement.AffinePolar.coordinates,
    `QIso.Supplement.AffinePolar.Rays.field, `QIso.Supplement.AffinePolar.Rays.multiplier,
    `QIso.Supplement.AffinePolar.Fixed.scalar, `QIso.Supplement.AffinePolar.Graph.unique,
    `QIso.Supplement.AffinePolar.Fixed.on_plane, `QIso.Supplement.AffinePolar.scalar_axis,
    `QIso.Supplement.AffinePolar.balanced, `QIso.Supplement.AffinePolar.on_square,
    `QIso.Supplement.Recognition.PolarRange.short, `QIso.Supplement.Recognition.short_independent,
    `QIso.Supplement.AffinePolar.Calibrated.at_edge, `QIso.Supplement.AffinePolar.Calibrated.open_chart,
    `QIso.Supplement.AffinePolar.Translates.additive, `QIso.Supplement.AffinePolar.translates,
    `QIso.Supplement.ProjectiveLine.translation_law, `QIso.Supplement.Recognition.test_pair,
    `QIso.Supplement.Recognition.perp_span, `QIso.Supplement.PolarPair.residual_slide]
  inspect `QIso.Supplement.AffinePolar.matched true affine.tail (retired ++ external)
  let realization := affine ++ [`QIso.Supplement.Realization.linear_case,
    `QIso.Supplement.Realization.ordinary_joins, `QIso.Supplement.Realization.polar_case,
    `QIso.Supplement.Realization.transpose_generator, `QIso.Supplement.Realization.dual_generated,
    `QIso.Supplement.Realization.Lift.triangle, `QIso.Supplement.Realization.compare_choices,
    `QIso.Supplement.Realization.compatible_sum, `QIso.Supplement.Realization.Lifted.on_line,
    `QIso.Supplement.Realization.Lifted.field, `QIso.Supplement.Realization.Implements.induces,
    `QIso.Supplement.AffinePolar.Models.compare, `QIso.Supplement.AffinePolar.Models.derived,
    `QIso.Supplement.AffinePolar.Models.quadratic, `QIso.Supplement.Realization.polar_induces]
  inspect `QIso.Supplement.Realization.generators true realization
    (external ++ [`QIso.Supplement.MatrixAutomorphismInput, `QIso.Supplement.SimpleImage])
  let projective := recognition ++ realization ++ [`QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms, `QIso.Supplement.Realization.generators,
    `QIso.Supplement.projective_of_rows, `QIso.Supplement.automorphisms_of_generators]
  inspect `QIso.Supplement.projective_law true projective (retired ++ external)
  let exactLift := projective ++ [
    `QIso.Supplement.projective_law, `QIso.Supplement.matrix_image,
    `QIso.Supplement.ExactLift.additive_scalar, `QIso.Supplement.ExactLift.commutant,
    `QIso.Supplement.ExactLift.commutative, `QIso.Supplement.ExactLift.scalar,
    `QIso.Supplement.ExactLift.fibre, `QIso.Supplement.ExactLift.core,
    `QIso.Supplement.ExactLift.graph, `QIso.Supplement.ExactLift.unique,
    `QIso.Supplement.ExactLift.exact_of_projective, `QIso.Twins.Projective.onCore,
    `QIso.Twins.Pair.Core.descent, `QIso.Twins.Pair.Core.unique, `QIso.Twins.dual_injective]
  inspect `QIso.Supplement.ExactLift.natural true exactLift (retired ++ external ++ [
    `QIso.Tensor.Problem.NaturalAction.abelian, `QIso.Tensor.Problem.commuting.field])
  let pairs := [`QIso.Supplement.AltAction.shift, `QIso.Supplement.AltAction.follow,
    `QIso.Supplement.AltAction.generate, `QIso.Supplement.AltAction.two_swaps]
  let linearPairs := [`QIso.Supplement.SL.signed, `QIso.Supplement.SL.exchange,
    `QIso.Supplement.SL.Signed.move, `QIso.Supplement.SL.Signed.diagonal,
    `QIso.Supplement.SL.finish, `QIso.Supplement.SL.difference,
    `QIso.Supplement.SL.signs_generate, `QIso.Supplement.SL.fill, `QIso.Supplement.SL.isolate,
    `QIso.Supplement.SL.rotate, `QIso.Supplement.LinearPair.close]
  inspect `QIso.Supplement.SL.pair true linearPairs (retired ++ external)
  inspect `QIso.Supplement.LinearImage.model true [`QIso.Supplement.special_range,
    `QIso.Supplement.special_derived] (retired ++ external)
  let polarSimple := [`QIso.Supplement.Simplicity.polar_simple, `QIso.Supplement.Simplicity.central_kernel,
    `QIso.Supplement.Simplicity.simple_of_kernel, `QIso.Supplement.Simplicity.no_class_two,
    `QIso.Supplement.Simplicity.transitive, `QIso.Supplement.Simplicity.common_opposite,
    `QIso.Supplement.Simplicity.common_orthogonal, `QIso.Supplement.Simplicity.concentrated,
    `QIso.Supplement.Simplicity.triple, `QIso.Supplement.Simplicity.generates,
    `QIso.Supplement.Simplicity.match_vector, `QIso.Supplement.Simplicity.at_pivot,
    `QIso.Supplement.Simplicity.long, `QIso.Supplement.Isometry.perfect,
    `QIso.Supplement.Simplicity.centralize, `QIso.Supplement.Simplicity.seeing,
    `QIso.Supplement.Simplicity.deep, `QIso.Supplement.Simplicity.deep_short,
    `QIso.Supplement.Simplicity.deep_long, `QIso.Supplement.Simplicity.commutator_long,
    `QIso.Supplement.Isometry.basic_generates, `QIso.Supplement.Isometry.reduce_two,
    `QIso.Supplement.Isometry.alternating.shiftable, `QIso.Supplement.Isometry.displacement_pair,
    `QIso.Supplement.Recognition.polar_pairs, `QIso.Supplement.AffinePolar.central]
  let linearSimple := [`QIso.Supplement.Simplicity.linear_simple,
    `QIso.Supplement.Simplicity.nonidentity, `QIso.Supplement.Simplicity.linear_kernel,
    `QIso.Supplement.SL.central, `QIso.Supplement.Simplicity.simple_of_kernel]
  inspect `QIso.Supplement.ClassicalFrom.simple true (polarSimple ++ linearSimple)
    (retired ++ external ++ [`QIso.Supplement.PolarPair.pair, `QIso.Supplement.PolarPair.derived_pair])
  inspect `QIso.Supplement.Simplicity.polar_simple true polarSimple.tail
    (retired ++ external ++ [`QIso.Supplement.PolarPair.pair, `QIso.Supplement.PolarPair.derived_pair])
  inspect `QIso.Supplement.Simplicity.linear_simple true linearSimple.tail
    (retired ++ external ++ [`QIso.Supplement.SL.kernel])
  let polarPairs := [`QIso.Supplement.Simplicity.generates, `QIso.Supplement.Simplicity.match_vector,
    `QIso.Supplement.PolarPair.pair_chart, `QIso.Supplement.PolarPair.maximal_chart,
    `QIso.Supplement.FullDegree.scalar_formula, `QIso.Supplement.PolarPair.residual_slide,
    `QIso.Supplement.PolarPair.Packet.tail_visible, `QIso.Supplement.PolarPair.Packet.split_visible,
    `QIso.Supplement.PolarPair.packet, `QIso.Supplement.PolarPair.three_norms,
    `QIso.Supplement.PolarPair.combine, `QIso.Supplement.PolarPair.Lowers.exponent,
    `QIso.Supplement.PolarPair.Slide.power, `QIso.Supplement.Rotation.choose,
    `QIso.Supplement.Rotation.coefficients, `QIso.Supplement.Rotation.recover,
    `QIso.Supplement.Rotation.braid, `QIso.Supplement.Rotation.rotations,
    `QIso.Supplement.Rotation.cycle, `QIso.Supplement.Rotation.twice,
    `QIso.Supplement.Rotation.ternary_edge, `QIso.Supplement.Rotation.ternary_sq,
    `QIso.Supplement.Rotation.turn_pair, `QIso.Supplement.Rotation.ternary_recover,
    `QIso.Supplement.PolarPair.tail_coefficient, `QIso.Supplement.PolarPair.Roots.probe,
    `QIso.Supplement.Rotation.unit_edge, `QIso.Supplement.SL.weights,
    `QIso.Supplement.PolarPair.Packet.positive,
    `QIso.Supplement.PolarPair.Packet.negative, `QIso.Supplement.PolarPair.Packet.gets_central,
    `QIso.Supplement.PolarPair.Slide.read, `QIso.Supplement.PolarPair.Packet.full,
    `QIso.Supplement.PolarPair.paired_parameters, `QIso.Supplement.PolarPair.Packet.stored_at,
    `QIso.Supplement.PolarPair.FullAt.escape, `QIso.Supplement.PolarPair.everywhere,
    `QIso.Supplement.PolarPair.criterion, `QIso.Supplement.PolarPair.by_points,
    `QIso.Supplement.PolarPair.FullAt.contains]
  let pairFree := retired ++ external ++ [`QIso.Supplement.Simplicity.polar_simple,
    `QIso.Supplement.Simplicity.linear_simple, `QIso.Supplement.ClassicalFrom.simple,
    `QIso.Supplement.PolarPair.simple_quotient, `QIso.Supplement.Simplicity.central_kernel]
  inspect `QIso.Supplement.PolarPair.derived_pair true polarPairs pairFree
  inspect `QIso.Supplement.PolarPair.pair true polarPairs pairFree
  let classicalPairs := polarPairs ++ [`QIso.Supplement.PolarPair.derived_pair, `QIso.Supplement.LinearImage.special,
    `QIso.Supplement.Classical.presentation, `QIso.Supplement.SL.pair]
  inspect `QIso.Supplement.Classical.derived_pair true classicalPairs pairFree
  inspect `QIso.Supplement.ClassicalFrom.pair true classicalPairs pairFree
  inspect `QIso.Supplement.LargeClassical.pair true classicalPairs (retired ++ external)
  let threePlanes := [
    `QIso.Supplement.RankThree.pair, `QIso.Supplement.RankThree.small,
    `QIso.Supplement.RankThree.with_long, `QIso.Supplement.RankThree.recover,
    `QIso.Supplement.RankThree.without_long, `QIso.Supplement.RankThree.new_direction,
    `QIso.Supplement.RankThree.block, `QIso.Supplement.RankThree.shear,
    `QIso.Supplement.RankThree.binary_pair, `QIso.Supplement.RankThree.binary,
    `QIso.Supplement.RankThree.turn, `QIso.Supplement.RankThree.cube,
    `QIso.Supplement.RankThree.scalar, `QIso.Supplement.RankThree.regular,
    `QIso.Supplement.RankThree.directions, `QIso.Supplement.RankThree.ready,
    `QIso.Supplement.PolarPair.combine_local, `QIso.Supplement.PolarPair.Packet.central_if]
  inspect `QIso.Supplement.RankThree.pair true threePlanes (retired ++ external)
  let pivots := [
    `QIso.Supplement.Pivot.ternary, `QIso.Supplement.Pivot.from_turn,
    `QIso.Supplement.Pivot.quarter, `QIso.Supplement.Pivot.fourth,
    `QIso.Supplement.Pivot.exhaust, `QIso.Supplement.Pivot.twice,
    `QIso.Supplement.Pivot.inside_diff, `QIso.Supplement.Pivot.difference,
    `QIso.Supplement.Pivot.prime, `QIso.Supplement.Pivot.multiples,
    `QIso.Supplement.Pivot.long_sum, `QIso.Supplement.Pivot.pack,
    `QIso.Supplement.Pivot.pair]
  inspect `QIso.Supplement.Pivot.ternary true pivots (retired ++ external)
  let commonAxes := [
    `QIso.Supplement.Mirror.Axes.independent, `QIso.Supplement.Mirror.Axes.ext,
    `QIso.Supplement.Mirror.Axes.swap, `QIso.Supplement.Mirror.Axes.weights,
    `QIso.Supplement.Mirror.packed, `QIso.Supplement.Mirror.scalar,
    `QIso.Supplement.Mirror.spans, `QIso.Supplement.Mirror.cast,
    `QIso.Supplement.Mirror.multiples, `QIso.Supplement.Mirror.unitary,
    `QIso.Supplement.Mirror.diagonal, `QIso.Supplement.Mirror.nonalternating,
    `QIso.Supplement.Mirror.reflect, `QIso.Supplement.Mirror.transfer,
    `QIso.Supplement.Mirror.exchange, `QIso.Supplement.Mirror.opposite,
    `QIso.Supplement.Mirror.powers, `QIso.Supplement.Mirror.Diagonal.power,
    `QIso.Supplement.Mirror.Diagonal.commutes, `QIso.Supplement.Mirror.Diagonal.conj,
    `QIso.Supplement.Mirror.conjugate, `QIso.Supplement.Mirror.fill,
    `QIso.Supplement.Mirror.eigen, `QIso.Supplement.Mirror.pair]
  let fourAxes := [
    `QIso.Supplement.Mirror.four_small, `QIso.Supplement.Mirror.four,
    `QIso.Supplement.Mirror.double_swap, `QIso.Supplement.Mirror.other,
    `QIso.Supplement.Mirror.return_line, `QIso.Supplement.Mirror.across_move]
  let fiveAxes := [
    `QIso.Supplement.Mirror.five_small, `QIso.Supplement.Mirror.five,
    `QIso.Supplement.Mirror.five_unitary, `QIso.Supplement.Mirror.ternary_axes,
    `QIso.Supplement.Mirror.rank_one, `QIso.Supplement.Mirror.equal_lengths,
    `QIso.Supplement.Mirror.odd, `QIso.Supplement.Mirror.signed,
    `QIso.Supplement.Mirror.binary, `QIso.Supplement.Mirror.cycle,
    `QIso.Supplement.Mirror.Cycle.spread, `QIso.Supplement.Mirror.Cycle.diag,
    `QIso.Supplement.Mirror.no_long, `QIso.Supplement.Mirror.small_field]
  inspect `QIso.Supplement.Mirror.four_small true (commonAxes ++ fourAxes ++ pivots) (retired ++ external)
  inspect `QIso.Supplement.Mirror.five_small true (commonAxes ++ fiveAxes) (retired ++ external)
  let minusSix := [
    `QIso.Supplement.MinusSix.six, `QIso.Supplement.MinusSix.extend,
    `QIso.Supplement.MinusSix.nonsplit, `QIso.Supplement.MinusSix.Simplex.generators,
    `QIso.Supplement.MinusSix.ordinary, `QIso.Supplement.MinusSix.Ordinary.no_long,
    `QIso.Supplement.MinusSix.anisotropic, `QIso.Supplement.MinusSix.choose_second,
    `QIso.Supplement.MinusSix.length, `QIso.Supplement.MinusSix.triangle,
    `QIso.Supplement.MinusSix.split, `QIso.Supplement.MinusSix.gap,
    `QIso.Supplement.MinusSix.points_exist, `QIso.Supplement.MinusSix.assemble,
    `QIso.Supplement.MinusSix.Simplex.independent, `QIso.Supplement.MinusSix.Simplex.all,
    `QIso.Supplement.MinusSix.Simplex.ext, `QIso.Supplement.MinusSix.Simplex.swap,
    `QIso.Supplement.MinusSix.Simplex.doubling, `QIso.Supplement.MinusSix.Simplex.across,
    `QIso.Supplement.MinusSix.Simplex.linear, `QIso.Supplement.MinusSix.Simplex.transposition,
    `QIso.Supplement.MinusSix.normalizes, `QIso.Supplement.MinusSix.translation,
    `QIso.Supplement.MinusSix.differences, `QIso.Supplement.MinusSix.propagation,
    `QIso.Supplement.MinusSix.recover]
  inspect `QIso.Supplement.MinusSix.six true (minusSix ++ threePlanes) (retired ++ external)
  let fixedPairs := minusSix ++ commonAxes ++ fourAxes ++ fiveAxes ++ pivots ++ threePlanes ++ [
    `QIso.Supplement.Unital.Frame.generators, `QIso.Supplement.Unital.Frame.large,
    `QIso.Supplement.Unital.Frame.tiny, `QIso.Supplement.Unital.order_216,
    `QIso.Supplement.Unital.Frame.order, `QIso.Supplement.Unital.Frame.root_order,
    `QIso.Supplement.Unital.Frame.acts, `QIso.Supplement.Unital.Frame.exchange,
    `QIso.Supplement.RankOne.fixed_axis, `QIso.Supplement.RankOne.all_scales,
    `QIso.Supplement.RankOne.twisted_parameters, `QIso.Supplement.RankOne.ParametersAt.long,
    `QIso.Supplement.FullDegree.central_small, `QIso.Supplement.FullDegree.commutator_of_parameters,
    `QIso.Supplement.FullDegree.arbitrary, `QIso.Supplement.SmallRank.over_two,
    `QIso.Supplement.SmallRank.slide_unit, `QIso.Supplement.SmallRank.dilation,
    `QIso.Supplement.NormCircle.small, `QIso.Supplement.NormCircle.four,
    `QIso.Supplement.Conic.nonsplit, `QIso.Supplement.Conic.plane,
    `QIso.Supplement.Conic.line, `QIso.Supplement.Conic.Data.cover,
    `QIso.Supplement.Conic.Data.all, `QIso.Supplement.Conic.Data.no_long,
    `QIso.Supplement.Conic.Data.equal, `QIso.Supplement.Conic.Data.represent,
    `QIso.Supplement.Conic.Data.upper, `QIso.Supplement.Conic.Data.lower,
    `QIso.Supplement.Conic.Data.cone, `QIso.Supplement.Conic.Data.fill,
    `QIso.Supplement.NormCircle.basis, `QIso.Supplement.NormCircle.domain,
    `QIso.Supplement.NormCircle.product, `QIso.Supplement.PolarIndex.odd_line,
    `QIso.Supplement.RankOne.three, `QIso.Supplement.RankOne.combine,
    `QIso.Supplement.RankOne.single, `QIso.Supplement.RankOne.cyclic,
    `QIso.Supplement.RankOne.one_line, `QIso.Supplement.RankOne.third,
    `QIso.Supplement.RankOne.independent, `QIso.Supplement.RankOne.nonfixed,
    `QIso.Supplement.RankOne.prescribe_ratio, `QIso.Supplement.RankOne.exchange_family,
    `QIso.Supplement.RankOne.turn, `QIso.Supplement.RankOne.pivot_full,
    `QIso.Supplement.RankOne.Flips.recover, `QIso.Supplement.RankOne.Flips.exchange,
    `QIso.Supplement.FixedPair.four, `QIso.Supplement.FixedPair.no_long,
    `QIso.Supplement.FixedPair.edges, `QIso.Supplement.FixedPair.commutes,
    `QIso.Supplement.FixedPair.at_point, `QIso.Supplement.SmallRank.cover,
    `QIso.Supplement.FixedPair.with_long, `QIso.Supplement.FixedPair.recover,
    `QIso.Supplement.FixedPair.solid, `QIso.Supplement.FixedPair.grows_tilt,
    `QIso.Supplement.FixedPair.tilt, `QIso.Supplement.FixedPair.seed_at,
    `QIso.Supplement.PolarPair.seed_of_nonzero, `QIso.Supplement.FixedPair.pair, `QIso.Supplement.FixedPair.combine,
    `QIso.Supplement.FixedPair.two, `QIso.Supplement.FixedPair.three,
    `QIso.Supplement.FixedPair.extract, `QIso.Supplement.FixedPair.ray,
    `QIso.Supplement.FixedPair.Ray.triangle, `QIso.Supplement.FixedPair.Ray.both,
    `QIso.Supplement.FixedPair.parameters, `QIso.Supplement.FixedPair.choose,
    `QIso.Supplement.FixedPair.triangular, `QIso.Supplement.FixedPair.Upper.scale,
    `QIso.Supplement.SmallRank.ready, `QIso.Supplement.SmallRank.generates]
  inspect `QIso.Supplement.small_generators true fixedPairs
    (retired ++ external ++ [`QIso.Supplement.PolarPair.derived_pair])
  inspect `QIso.Supplement.ClassicalFrom.generators true (fixedPairs ++ classicalPairs ++
    [`QIso.Supplement.ClassicalFrom.reduced, `QIso.Supplement.ClassicalFrom.pair,
     `QIso.Supplement.small_generators, `QIso.Supplement.SLImage.pair,
     `QIso.Supplement.AltAction.pair]) (retired ++ external)
  let upperTriangle := [
    `QIso.Supplement.SimplyLaced.LocalData.onto, `QIso.Supplement.SimplyLaced.LocalData.detects,
    `QIso.Supplement.SimplyLaced.LocalData.separate, `QIso.Supplement.SimplyLaced.Separation.test,
    `QIso.Supplement.SimplyLaced.Separation.reflect, `QIso.Supplement.SimplyLaced.LocalData.axis,
    `QIso.Supplement.SimplyLaced.LocalData.chart, `QIso.Supplement.SimplyLaced.LocalData.size,
    `QIso.Supplement.SimplyLaced.LocalData.rotate, `QIso.Supplement.SimplyLaced.LocalData.unrotate,
    `QIso.Supplement.SimplyLaced.Form.Root.orbit, `QIso.Supplement.SimplyLaced.Form.Pos.descend,
    `QIso.Supplement.SimplyLaced.Form.sign, `QIso.Supplement.SimplyLaced.Form.even_norm]
  let shapePair := upperTriangle ++ [
    `QIso.Supplement.SimplyLaced.LocalData.pair, `QIso.Supplement.SimplyLaced.LocalData.entry,
    `QIso.Supplement.SimplyLaced.LocalData.roots, `QIso.Supplement.SimplyLaced.LocalData.bracket,
    `QIso.Supplement.SimplyLaced.Shape.entry, `QIso.Supplement.SimplyLaced.Shape.steps,
    `QIso.Supplement.SimplyLaced.Shape.fork, `QIso.Supplement.SimplyLaced.Form.past,
    `QIso.Supplement.SimplyLaced.Form.head_tail, `QIso.Supplement.SimplyLaced.Form.path_root,
    `QIso.Supplement.SimplyLaced.Roots.generators, `QIso.Supplement.SimplyLaced.Roots.binary,
    `QIso.Supplement.SimplyLaced.Roots.nonbinary, `QIso.Supplement.SimplyLaced.Extraction.both,
    `QIso.Supplement.SimplyLaced.Form.recover, `QIso.Supplement.SimplyLaced.Form.word_fixed,
    `QIso.Supplement.SimplyLaced.Fork.cyclic]
  inspect `QIso.Supplement.SimplyLaced.LocalData.pair true shapePair (retired ++ external)
  inspect `QIso.Supplement.SimplyLaced.LocalData.small true [
    `QIso.Supplement.SimplyLaced.LocalData.adjacent, `QIso.Supplement.SimplyLaced.LocalData.detects,
    `QIso.Supplement.SimplyLaced.Shape.connected, `QIso.Supplement.SimplyLaced.Form.small,
    `QIso.Supplement.SimplyLaced.Form.peel_graph, `QIso.Supplement.SimplyLaced.Form.few,
    `QIso.Supplement.SimplyLaced.Form.joined_root, `QIso.Supplement.SimplyLaced.Form.degree]
    (retired ++ external)
  let transverse := upperTriangle ++ [
    `QIso.Supplement.SimplyLaced.LocalData.lower, `QIso.Supplement.SimplyLaced.LocalData.directions,
    `QIso.Supplement.SimplyLaced.LocalData.fused, `QIso.Supplement.SimplyLaced.LocalData.linear,
    `QIso.Supplement.SimplyLaced.LocalData.pointwise, `QIso.Supplement.SimplyLaced.LocalData.parameter,
    `QIso.Supplement.SimplyLaced.LocalData.Acts.realize, `QIso.Supplement.SimplyLaced.LocalData.Acts.rotate,
    `QIso.Supplement.SimplyLaced.LocalData.Acts.unrotate, `QIso.Supplement.SimplyLaced.LocalData.Acts.through,
    `QIso.Supplement.SimplyLaced.LocalData.Acts.back, `QIso.Supplement.SimplyLaced.Form.transversal,
    `QIso.Supplement.SimplyLaced.Form.apart, `QIso.Supplement.SimplyLaced.Form.partner,
    `QIso.Supplement.SimplyLaced.Form.paired, `QIso.Supplement.Fusion.Directions.bound,
    `QIso.Supplement.Fusion.Directions.index, `QIso.Supplement.Fusion.Directions.pairing,
    `QIso.Supplement.Fusion.Directions.complete, `QIso.Supplement.SimplyLaced.Form.select,
    `QIso.Supplement.SimplyLaced.Form.tall, `QIso.Supplement.SimplyLaced.Shape.branch,
    `QIso.Supplement.SimplyLaced.Shape.range, `QIso.Supplement.SimplyLaced.Shape.short_stem,
    `QIso.Supplement.SimplyLaced.Form.ramp_norm, `QIso.Supplement.SimplyLaced.Form.height_bound,
    `QIso.Supplement.SimplyLaced.Form.height_sum]
  let noOrderTable := retired ++ external ++ [
    `QIso.Supplement.SimplyLaced.LocalData.pair, `QIso.Supplement.Panels.Covered.square,
    `QIso.Supplement.Hexagon.Covered.test, `QIso.Supplement.Index.aut_pair,
    `QIso.Supplement.Fusion.Power.pair]
  inspect `QIso.Supplement.SimplyLaced.LocalData.degree true
    (transverse ++ [`QIso.Supplement.Fusion.Line.degree]) noOrderTable
  let traceBound := transverse ++ [
    `QIso.Supplement.SimplyLaced.LocalData.power, `QIso.Supplement.SimplyLaced.Shape.budget,
    `QIso.Supplement.SimplyLaced.root_budget, `QIso.Supplement.SimplyLaced.Form.trace_bound,
    `QIso.Supplement.SimplyLaced.Form.trace, `QIso.Supplement.SimplyLaced.Form.coordinate_sum,
    `QIso.Supplement.SimplyLaced.Form.moment, `QIso.Supplement.SimplyLaced.Form.root_count,
    `QIso.Supplement.Fusion.power_of_field]
  inspect `QIso.Supplement.SimplyLaced.LocalData.power true traceBound noOrderTable
  inspect `QIso.Supplement.SimplyLaced.Form.longest true [
    `QIso.Supplement.SimplyLaced.Form.maximum, `QIso.Supplement.SimplyLaced.Form.increase,
    `QIso.Supplement.SimplyLaced.Form.Pos.induction] (retired ++ external)
  inspect `QIso.Supplement.SimplyLaced.Form.unique_word true [
    `QIso.Supplement.SimplyLaced.Form.trivial, `QIso.Supplement.SimplyLaced.Form.shorten,
    `QIso.Supplement.SimplyLaced.Form.crossing, `QIso.Supplement.SimplyLaced.Form.switch] (retired ++ external)
  let forkPair := [
    `QIso.Supplement.SimplyLaced.Pinned.pair, `QIso.Supplement.SimplyLaced.Roots.generators,
    `QIso.Supplement.SimplyLaced.Roots.binary, `QIso.Supplement.SimplyLaced.Roots.nonbinary,
    `QIso.Supplement.SimplyLaced.Roots.full, `QIso.Supplement.SimplyLaced.Roots.rotate,
    `QIso.Supplement.SimplyLaced.Roots.invariant, `QIso.Supplement.SimplyLaced.Roots.close,
    `QIso.Supplement.SimplyLaced.Extraction.both, `QIso.Supplement.SimplyLaced.Extraction.extract,
    `QIso.Supplement.SimplyLaced.Extraction.first, `QIso.Supplement.SimplyLaced.Roots.Cartan.weights,
    `QIso.Supplement.SimplyLaced.Roots.Cartan.rotate_t, `QIso.Supplement.SimplyLaced.Roots.Cartan.fix_t,
    `QIso.Supplement.SimplyLaced.Roots.Cartan.advance, `QIso.Supplement.SimplyLaced.Roots.Cartan.fixed,
    `QIso.Supplement.SimplyLaced.Weight.through, `QIso.Supplement.SimplyLaced.Weight.image,
    `QIso.Supplement.SimplyLaced.Weight.central, `QIso.Supplement.SimplyLaced.Weight.diagonal,
    `QIso.Supplement.SimplyLaced.Weight.monomial, `QIso.Supplement.SimplyLaced.Fork.cyclic,
    `QIso.Supplement.SimplyLaced.Fork.third, `QIso.Supplement.SimplyLaced.Form.walk,
    `QIso.Supplement.SimplyLaced.Form.peel, `QIso.Supplement.SimplyLaced.Form.advance,
    `QIso.Supplement.SimplyLaced.Form.recover, `QIso.Supplement.SimplyLaced.Form.sum_root,
    `QIso.Supplement.SimplyLaced.Form.negate_sum, `QIso.Supplement.SimplyLaced.Form.word_fixed,
    `QIso.Supplement.SimplyLaced.Form.word_orthogonal, `QIso.Supplement.SimplyLaced.Form.word_injective,
    `QIso.Supplement.SimplyLaced.Form.strict, `QIso.Supplement.SimplyLaced.Form.subtract,
    `QIso.Supplement.SimplyLaced.Form.radical]
  inspect `QIso.Supplement.SimplyLaced.Pinned.pair true forkPair
    (retired ++ external ++ [`QIso.Supplement.Hexagon.Pinned.pair])
  let mixedBinary := [
    `QIso.Supplement.MixedPair.Axes.Path.pair_binary, `QIso.Supplement.MixedPair.Axes.Rotation.binary,
    `QIso.Supplement.MixedPair.Axes.Rotation.last_turns, `QIso.Supplement.MixedPair.Binary.cube,
    `QIso.Supplement.MixedPair.Binary.x_two, `QIso.Supplement.MixedPair.Binary.last,
    `QIso.Supplement.MixedPair.Binary.remove, `QIso.Supplement.MixedPair.Edge.first_word,
    `QIso.Supplement.MixedPair.Edge.second_word, `QIso.Supplement.MixedPair.Edge.reverse_step,
    `QIso.Supplement.MixedPair.Edge.braid, `QIso.Supplement.MixedPair.Edge.final,
    `QIso.Supplement.MixedPair.Edge.initial]
  let mixedRegular := [
    `QIso.Supplement.MixedPair.Axes.Split.pair, `QIso.Supplement.MixedPair.Axes.Twisted.pair,
    `QIso.Supplement.MixedPair.Axes.Cartan.stable, `QIso.Supplement.MixedPair.Axes.Stable.rotate,
    `QIso.Supplement.MixedPair.Axes.Stable.criterion, `QIso.Supplement.MixedPair.Axes.Rotation.regular,
    `QIso.Supplement.MixedPair.Axes.Rotation.start, `QIso.Supplement.MixedPair.Axes.constant,
    `QIso.Supplement.MixedPair.Axes.upper_period, `QIso.Supplement.MixedPair.Axes.scalar_period,
    `QIso.Supplement.MixedPair.Axes.inverse_generator, `QIso.Supplement.MixedPair.Axes.generator_ne_one,
    `QIso.Supplement.MixedPair.Moves.transport, `QIso.Supplement.MixedPair.isolate,
    `QIso.Supplement.MixedPair.moves, `QIso.Supplement.MixedPair.transitive,
    `QIso.Supplement.Hexagon.norm_generator]
  let mixedPath := mixedBinary ++ mixedRegular ++ [
    `QIso.Supplement.MixedPair.Pinned.pair, `QIso.Supplement.MixedPair.Axes.Path.rotation,
    `QIso.Supplement.MixedPair.Axes.Rotation.full, `QIso.Supplement.MixedPair.Edge.swap,
    `QIso.Supplement.MixedPair.Edge.shift, `QIso.Supplement.MixedPair.separate,
    `QIso.Supplement.MixedPair.Remote.fixed, `QIso.Supplement.MixedPair.Remote.commute,
    `QIso.Supplement.SimplyLaced.StringLaw.interchange]
  let noMixedShortcut := retired ++ external ++ [`QIso.Supplement.Hexagon.Pinned.pair,
    `QIso.Supplement.SimplyLaced.Pinned.pair]
  inspect `QIso.Supplement.MixedPair.Pinned.pair true mixedPath noMixedShortcut
  inspect `QIso.Supplement.MixedPair.Axes.Path.pair_binary true mixedBinary
    (noMixedShortcut ++ mixedRegular)
  inspect `QIso.Supplement.PairInput.residual true (mixedPath ++
    [`QIso.Supplement.Hexagon.Pinned.pair, `QIso.Supplement.SimplyLaced.Pinned.pair])
    (retired ++ [`QIso.Factors.PairGeneration, `QIso.Supplement.PairInput.full])
  let pinnedPair := [
    `QIso.Supplement.Hexagon.Pinned.pair, `QIso.Supplement.Hexagon.Pinning.generators,
    `QIso.Supplement.Hexagon.Pinning.full, `QIso.Supplement.Hexagon.Pinning.power,
    `QIso.Supplement.Hexagon.Pinning.extract, `QIso.Supplement.Hexagon.Pinning.generate,
    `QIso.Supplement.Hexagon.Axis.orbit, `QIso.Supplement.Hexagon.norm_generator]
  let coroots := pinnedPair ++ [
    `QIso.Supplement.Hexagon.Coroots.pinned, `QIso.Supplement.Hexagon.Coroots.pinning,
    `QIso.Supplement.Hexagon.Edge.rotation, `QIso.Supplement.Hexagon.Edge.coordinates,
    `QIso.Supplement.Hexagon.Edge.inj, `QIso.Supplement.Hexagon.Edge.kernel]
  inspect `QIso.Supplement.Hexagon.Pinned.pair true pinnedPair (retired ++ external)
  inspect `QIso.Supplement.Hexagon.split_pair true coroots (retired ++ external)
  inspect `QIso.Supplement.Hexagon.cubic_pair true coroots (retired ++ external)
  let galleryCore := [
    `QIso.Supplement.Hexagon.Gallery.order, `QIso.Supplement.Hexagon.Gallery.polynomial,
    `QIso.Supplement.Hexagon.Gallery.borel_size, `QIso.Supplement.Hexagon.Gallery.cover,
    `QIso.Supplement.Hexagon.Gallery.atlas_size, `QIso.Supplement.Hexagon.Gallery.step_size,
    `QIso.Supplement.Hexagon.Gallery.strip_factor, `QIso.Supplement.Hexagon.Gallery.step_dvd,
    `QIso.Supplement.Hexagon.Gallery.two_steps, `QIso.Supplement.Hexagon.Gallery.along,
    `QIso.Supplement.Hexagon.Gallery.divides, `QIso.Supplement.Hexagon.Gallery.size,
    `QIso.Supplement.Hexagon.Gallery.cross, `QIso.Supplement.Hexagon.Gallery.peel]
  let galleryTest := galleryCore ++ pinnedPair ++ [
    `QIso.Supplement.Hexagon.Covered.test, `QIso.Supplement.Hexagon.Axis.gauss,
    `QIso.Supplement.Hexagon.Gallery.square, `QIso.Supplement.Hexagon.Gallery.test,
    `QIso.Supplement.Hexagon.Gallery.large_element, `QIso.Supplement.Hexagon.Gallery.compare]
  inspect `QIso.Supplement.Hexagon.Covered.test true galleryTest (retired ++ external)
  let chamber := [
    `QIso.Supplement.Hexagon.Gallery.align, `QIso.Supplement.Hexagon.Gallery.positive_power,
    `QIso.Supplement.Hexagon.Gallery.prime_index, `QIso.Supplement.Hexagon.Gallery.borel_card,
    `QIso.Supplement.Hexagon.Gallery.normalizer, `QIso.Supplement.Hexagon.Gallery.opposite_cell,
    `QIso.Supplement.Hexagon.Gallery.has_negative, `QIso.Supplement.Hexagon.Gallery.polar,
    `QIso.Supplement.Hexagon.Gallery.diagonal, `QIso.Supplement.Hexagon.Gallery.detect_image,
    `QIso.Supplement.Hexagon.Gallery.wall_root, `QIso.Supplement.Hexagon.Gallery.wall_bound,
    `QIso.Supplement.Hexagon.Gallery.polar', `QIso.Supplement.Hexagon.Gallery.turn_wall,
    `QIso.Supplement.Hexagon.Gallery.independent, `QIso.Supplement.Hexagon.Gallery.positives_perm,
    `QIso.Supplement.Hexagon.Gallery.negatives_perm, `QIso.Supplement.Hexagon.Gallery.preserves_t,
    `QIso.Supplement.Hexagon.Gallery.determined, `QIso.Supplement.Hexagon.Gallery.left_label,
    `QIso.Supplement.Hexagon.Gallery.right_label]
  let chamberLabels := chamber ++ [
    `QIso.Supplement.Hexagon.Axis.semilinear, `QIso.Supplement.Hexagon.Axis.fixes_opposite,
    `QIso.Supplement.Hexagon.Axis.pin]
  let rankOneLabels := [
    `QIso.Supplement.Hexagon.Axis.field_label, `QIso.Supplement.Hexagon.Axis.opposed,
    `QIso.Supplement.Hexagon.Axis.square_law, `QIso.Supplement.Hexagon.Axis.values,
    `QIso.Supplement.Hexagon.Axis.transfer, `QIso.Supplement.Hexagon.Axis.parameter,
    `QIso.Supplement.Hexagon.Axis.reflected, `QIso.Supplement.Hexagon.Axis.exchange,
    `QIso.Supplement.SL.difference]
  inspect `QIso.Supplement.Hexagon.Axis.opposed true rankOneLabels
    (retired ++ external ++ [`QIso.Supplement.Hexagon.Axis.Weight, `QIso.Supplement.Hexagon.Axis.semilinear])
  let panelAction := rankOneLabels ++ [
    `QIso.Supplement.Panels.Chambers.permutes, `QIso.Supplement.Panels.Chambers.positives,
    `QIso.Supplement.Panels.Chambers.negatives, `QIso.Supplement.Panels.Chambers.detect_image,
    `QIso.Supplement.Panels.Chambers.recover, `QIso.Supplement.Panels.Chambers.polar,
    `QIso.Supplement.Panels.Chambers.detect, `QIso.Supplement.Panels.Chambers.has_negative,
    `QIso.Supplement.Panels.Panel.recover, `QIso.Supplement.Panels.Panel.size,
    `QIso.Supplement.Panels.Panel.stabilizes, `QIso.Supplement.Panels.Panel.turn,
    `QIso.Supplement.Panels.Panel.cover, `QIso.Supplement.Panels.Frame.pos_le,
    `QIso.Supplement.Panels.Frame.neg_le, `QIso.Supplement.Panels.Frame.match_signs,
    `QIso.Supplement.Panels.Frame.determined, `QIso.Supplement.Panels.Frame.Permutes.preserves,
    `QIso.Supplement.Panels.Frame.Permutes.pos_fixed, `QIso.Supplement.Panels.Frame.Permutes.neg_fixed,
    `QIso.Supplement.Hexagon.Axis.opposed_distinct, `QIso.Supplement.Hexagon.Axis.agree,
    `QIso.Supplement.Panels.Chambers.align, `QIso.Supplement.Panels.Chambers.align_position,
    `QIso.Supplement.Panels.Chambers.unique_opposite, `QIso.Supplement.Hexagon.Opposition.align,
    `QIso.Supplement.Diagram.fixed, `QIso.Supplement.Diagram.Small.kernel]
  let panelOut := panelAction ++ [
    `QIso.Supplement.Panels.Covered.solvable, `QIso.Supplement.Panels.Chambers.outer,
    `QIso.Supplement.Hexagon.Opposition.outer, `QIso.Supplement.Panels.Frame.Permutes.solvable,
    `QIso.Supplement.Panels.Frame.Permutes.metabelian, `QIso.Supplement.Panels.Frame.Permutes.scalars,
    `QIso.Supplement.Hexagon.Axis.opposed_commutator, `QIso.Supplement.Hexagon.Axis.commutator_scalar,
    `QIso.Supplement.Diagram.Small.solvable]
  let panelCount := panelAction ++ [
    `QIso.Supplement.Panels.Covered.square, `QIso.Supplement.Panels.Chambers.square,
    `QIso.Supplement.Panels.Chambers.index, `QIso.Supplement.Panels.Chambers.bound,
    `QIso.Supplement.Panels.Chambers.separate, `QIso.Supplement.Panels.Chambers.prime,
    `QIso.Supplement.Hexagon.Opposition.index, `QIso.Supplement.Panels.Frame.Permutes.square_bound,
    `QIso.Supplement.Panels.Frame.Permutes.kernel_bound, `QIso.Supplement.Panels.label_product,
    `QIso.Supplement.Panels.field_factor, `QIso.Supplement.Panels.leaf_factors,
    `QIso.Supplement.Panels.Frame.order_in, `QIso.Supplement.Panels.Frame.size,
    `QIso.Supplement.Panels.Frame.disjoint, `QIso.Supplement.Hexagon.Axis.opposed_zero,
    `QIso.Supplement.Diagram.Small.factorial]
  let noPanelShortcut := retired ++ external ++ [
    `QIso.Supplement.Index.aut_pair, `QIso.Supplement.Hexagon.Covered.solvable,
    `QIso.Supplement.Hexagon.Axis.Weight, `QIso.Supplement.Hexagon.Axis.semilinear]
  inspect `QIso.Supplement.Panels.Covered.solvable true panelOut
    (noPanelShortcut ++ [`QIso.Supplement.Panels.Covered.square])
  inspect `QIso.Supplement.Panels.Covered.square true panelCount
    (noPanelShortcut ++ [`QIso.Supplement.Panels.Covered.solvable])
  let noForkFacts := noPanelShortcut ++ [
    `QIso.Supplement.SimplyLaced.Roots.Cartan, `QIso.Supplement.SimplyLaced.LocalData,
    `QIso.Supplement.SimplyLaced.Model.pair, `QIso.Supplement.SimplyLaced.Model.power,
    `QIso.Supplement.SimplyLaced.Model.outer]
  inspect `QIso.Supplement.SimplyLaced.Model true [
    `QIso.Supplement.SimplyLaced.SimpleMaps, `QIso.Supplement.SimplyLaced.Form,
    `QIso.Supplement.SimplyLaced.Shape] (noForkFacts ++ [
    `QIso.Supplement.SimplyLaced.RankTwo, `QIso.Supplement.Panels.Frame])
  inspect `QIso.Supplement.SimplyLaced.SimpleMaps.mk true [
    `QIso.Supplement.SimplyLaced.Form.Edge, `QIso.Supplement.SimplyLaced.AxisMap.U] (noForkFacts ++ [
    `QIso.Supplement.SimplyLaced.RankTwo, `QIso.Supplement.Panels.Frame,
    `QIso.Supplement.SimplyLaced.SimpleMaps.faithful])
  let localMaps := [
    `QIso.Supplement.SimplyLaced.SimpleMaps.faithful, `QIso.Supplement.SimplyLaced.SimpleMaps.nonzero,
    `QIso.Supplement.SimplyLaced.SimpleMaps.neighbor, `QIso.Supplement.SimplyLaced.Shape.has_edge,
    `QIso.Supplement.SimplyLaced.Shape.everywhere, `QIso.Supplement.SimplyLaced.Shape.connected,
    `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.faithful, `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.excludes,
    `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.twice, `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.component,
    `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.minus, `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.center_case,
    `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.scalar, `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.triangular,
    `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.upper, `QIso.Supplement.SimplyLaced.AxisMap.cell,
    `QIso.Supplement.SimplyLaced.AxisMap.off_diagonal, `QIso.Supplement.SimplyLaced.AxisMap.turn_matrix,
    `QIso.Supplement.SimplyLaced.AxisMap.Neighbor.move_turn, `QIso.Supplement.SimplyLaced.AxisMap.squares,
    `QIso.Supplement.SimplyLaced.StringLaw.block]
  inspect `QIso.Supplement.SimplyLaced.SimpleMaps.faithful true localMaps
    (noForkFacts ++ [
    `QIso.Supplement.SimplyLaced.RankTwo, `QIso.Supplement.SimplyLaced.RankTwo.restrict,
    `QIso.Supplement.Panels.Frame, `QIso.Supplement.SimplyLaced.Roots.Cartan,
    `QIso.Supplement.SimplyLaced.LocalData])
  let recognition := localMaps ++ [
    `QIso.Supplement.SimplyLaced.SimpleMaps.embed, `QIso.Supplement.SimplyLaced.SimpleMaps.frame,
    `QIso.Supplement.SimplyLaced.SimpleMaps.axis, `QIso.Supplement.SimplyLaced.maps_iff,
    `QIso.Supplement.SimplyLaced.model_iff_rankTwo]
  inspect `QIso.Supplement.SimplyLaced.model_iff_rankTwo true recognition noForkFacts
  inspect `QIso.Supplement.SimplyLaced.RankTwo.mk true [
    `QIso.Supplement.SimplyLaced.Form.Edge, `QIso.Supplement.SimplyLaced.Pin.side,
    `QIso.Supplement.Panels.Frame, `QIso.Supplement.Hexagon.Axis] noForkFacts
  let simpleAxes := [
    `QIso.Supplement.SimplyLaced.RankTwo.toLocal, `QIso.Supplement.SimplyLaced.RankTwo.motion,
    `QIso.Supplement.SimplyLaced.RankTwo.signs, `QIso.Supplement.SimplyLaced.RankTwo.reflect_label,
    `QIso.Supplement.SimplyLaced.RankTwo.orthogonal, `QIso.Supplement.SimplyLaced.RankTwo.extend,
    `QIso.Supplement.SimplyLaced.RankTwo.descend, `QIso.Supplement.SimplyLaced.RankTwo.realizes,
    `QIso.Supplement.SimplyLaced.RankTwo.path_exists, `QIso.Supplement.SimplyLaced.RankTwo.Path.unique,
    `QIso.Supplement.SimplyLaced.Form.diamond, `QIso.Supplement.SimplyLaced.RankTwo.Determined.twice,
    `QIso.Supplement.SimplyLaced.RankTwo.Determined.braid, `QIso.Supplement.SimplyLaced.RankTwo.Determined.turn,
    `QIso.Supplement.SimplyLaced.Pin.transported, `QIso.Supplement.SimplyLaced.RankTwo.two_steps,
    `QIso.Supplement.SimplyLaced.RankTwo.exchange, `QIso.Supplement.SimplyLaced.RankTwo.interchange,
    `QIso.Supplement.SimplyLaced.RankTwo.commutable, `QIso.Supplement.SimplyLaced.StringLaw.block,
    `QIso.Supplement.SimplyLaced.StringLaw.normalizes, `QIso.Supplement.SimplyLaced.StringLaw.swap_back,
    `QIso.Supplement.SimplyLaced.RankTwo.edge, `QIso.Supplement.SimplyLaced.RankTwo.perpendicular,
    `QIso.Supplement.SimplyLaced.RankTwo.acute, `QIso.Supplement.SimplyLaced.RankTwo.single,
    `QIso.Supplement.SimplyLaced.RankTwo.rotate, `QIso.Supplement.SimplyLaced.Form.pair_word,
    `QIso.Supplement.SimplyLaced.Form.minimum_pair, `QIso.Supplement.SimplyLaced.Form.joint_positive,
    `QIso.Supplement.SimplyLaced.Form.Shortest.one_side, `QIso.Supplement.SimplyLaced.Form.Shortest.other,
    `QIso.Supplement.SimplyLaced.Form.Pos.induction]
  inspect `QIso.Supplement.SimplyLaced.RankTwo.toLocal true simpleAxes
    (noPanelShortcut ++ [
    `QIso.Supplement.SimplyLaced.Roots.Cartan, `QIso.Supplement.SimplyLaced.LocalData.bracket,
    `QIso.Supplement.SimplyLaced.LocalData.chart, `QIso.Supplement.SimplyLaced.LocalData.detects,
    `QIso.Supplement.SimplyLaced.LocalData.exists_cartan, `QIso.Supplement.SimplyLaced.RankTwo.restrict,
    `QIso.Supplement.SimplyLaced.Model.data])
  inspect `QIso.Supplement.SimplyLaced.model_iff_local true (recognition ++ simpleAxes ++ [
    `QIso.Supplement.SimplyLaced.rankTwo_iff_local, `QIso.Supplement.SimplyLaced.RankTwo.restrict,
    `QIso.Supplement.SimplyLaced.RankTwo.double, `QIso.Supplement.SimplyLaced.LocalData.bracket,
    `QIso.Supplement.SimplyLaced.LocalData.onto]) noPanelShortcut
  let weights := [
    `QIso.Supplement.SimplyLaced.LocalData.exists_cartan, `QIso.Supplement.SimplyLaced.LocalData.cartan,
    `QIso.Supplement.SimplyLaced.LocalData.adjacent_weight, `QIso.Supplement.SimplyLaced.LocalData.remote,
    `QIso.Supplement.SimplyLaced.LocalData.repin, `QIso.Supplement.SimplyLaced.LocalData.newFrame,
    `QIso.Supplement.SimplyLaced.LocalData.coherent, `QIso.Supplement.SimplyLaced.Form.peel_graph,
    `QIso.Supplement.SimplyLaced.LocalData.inverse_edge, `QIso.Supplement.SimplyLaced.LocalData.shift,
    `QIso.Supplement.SimplyLaced.LocalData.edgeEquiv, `QIso.Supplement.SimplyLaced.LocalData.edgeMap,
    `QIso.Supplement.SimplyLaced.LocalData.edge_scalar, `QIso.Supplement.SimplyLaced.LocalData.linear_entry,
    `QIso.Supplement.SimplyLaced.LocalData.quadratic, `QIso.Supplement.SimplyLaced.LocalData.entry_add,
    `QIso.Supplement.SimplyLaced.LocalData.entry_compose, `QIso.Supplement.SimplyLaced.LocalData.neighbors,
    `QIso.Supplement.SimplyLaced.LocalData.string_stable, `QIso.Supplement.SimplyLaced.LocalData.turn_on,
    `QIso.Supplement.SimplyLaced.LocalData.string, `QIso.Supplement.SimplyLaced.LocalData.detects,
    `QIso.Supplement.SimplyLaced.LocalData.onto, `QIso.Supplement.SimplyLaced.Pin.component,
    `QIso.Supplement.SimplyLaced.Pin.switched, `QIso.Supplement.SimplyLaced.Pin.relabel,
    `QIso.Supplement.SimplyLaced.Pin.relabel_scale, `QIso.Supplement.SimplyLaced.Pin.reciprocal,
    `QIso.Supplement.SimplyLaced.Pin.orthogonal, `QIso.Supplement.Hexagon.Axis.opposed]
  inspect `QIso.Supplement.SimplyLaced.LocalData.exists_cartan true weights
    (noPanelShortcut ++ [
    `QIso.Supplement.SimplyLaced.Roots.Cartan.action, `QIso.Supplement.SimplyLaced.LocalData.parameter,
    `QIso.Supplement.SimplyLaced.LocalData.power, `QIso.Supplement.SimplyLaced.Model.data])
  let axisModel := recognition ++ simpleAxes ++ weights ++ [`QIso.Supplement.SimplyLaced.Model.data]
  inspect `QIso.Supplement.SimplyLaced.Model.data true axisModel noPanelShortcut
  let bruhat := axisModel ++ panelAction ++ [
    `QIso.Supplement.SimplyLaced.LocalData.chambers, `QIso.Supplement.SimplyLaced.LocalData.position,
    `QIso.Supplement.SimplyLaced.LocalData.descent, `QIso.Supplement.SimplyLaced.LocalData.exchange,
    `QIso.Supplement.SimplyLaced.LocalData.flip, `QIso.Supplement.SimplyLaced.LocalData.negative,
    `QIso.Supplement.SimplyLaced.LocalData.disjoint, `QIso.Supplement.SimplyLaced.LocalData.common_normal,
    `QIso.Supplement.SimplyLaced.LocalData.omit_simple, `QIso.Supplement.SimplyLaced.LocalData.rest_fixed,
    `QIso.Supplement.SimplyLaced.LocalData.rest_moved, `QIso.Supplement.SimplyLaced.LocalData.minus_normal,
    `QIso.Supplement.SimplyLaced.LocalData.opposite_primary, `QIso.Supplement.SimplyLaced.LocalData.impossible,
    `QIso.Supplement.SimplyLaced.LocalData.primary, `QIso.Supplement.SimplyLaced.LocalData.count,
    `QIso.Supplement.SimplyLaced.LocalData.normal_rest, `QIso.Supplement.SimplyLaced.LocalData.normalized,
    `QIso.Supplement.SimplyLaced.Form.Closed.erase, `QIso.Supplement.SimplyLaced.LocalData.sylow,
    `QIso.Supplement.SimplyLaced.LocalData.prime_index, `QIso.Supplement.SimplyLaced.LocalData.borel_card,
    `QIso.Supplement.SimplyLaced.LocalData.torus_prime, `QIso.Supplement.SimplyLaced.LocalData.divides,
    `QIso.Supplement.SimplyLaced.LocalData.scalar, `QIso.Supplement.SimplyLaced.LocalData.characters,
    `QIso.Supplement.SimplyLaced.LocalData.neighbor, `QIso.Supplement.SimplyLaced.LocalData.determined,
    `QIso.Supplement.SimplyLaced.LocalData.normalizer, `QIso.Supplement.SimplyLaced.LocalData.word_normal,
    `QIso.Supplement.SimplyLaced.LocalData.neutral, `QIso.Supplement.SimplyLaced.LocalData.agreement,
    `QIso.Supplement.SimplyLaced.LocalData.same_weight, `QIso.Supplement.SimplyLaced.LocalData.cover,
    `QIso.Supplement.SimplyLaced.LocalData.turn, `QIso.Supplement.SimplyLaced.LocalData.multiply,
    `QIso.Supplement.SimplyLaced.LocalData.cross, `QIso.Supplement.SimplyLaced.LocalData.gauss,
    `QIso.Supplement.SimplyLaced.LocalData.fold, `QIso.Supplement.SimplyLaced.LocalData.collect,
    `QIso.Supplement.SimplyLaced.LocalData.turn_mem, `QIso.Supplement.SimplyLaced.LocalData.torus_normalizes,
    `QIso.Supplement.SimplyLaced.LocalData.scale_mem, `QIso.Supplement.SimplyLaced.LocalData.normalize,
    `QIso.Supplement.SimplyLaced.Form.longest, `QIso.Supplement.SimplyLaced.Form.Opposes.square,
    `QIso.Supplement.SimplyLaced.Form.Opposes.flip, `QIso.Supplement.SimplyLaced.Form.shorten,
    `QIso.Supplement.SimplyLaced.Form.crossing, `QIso.Supplement.SimplyLaced.Form.descent,
    `QIso.Supplement.Hexagon.Axis.separate, `QIso.Supplement.Hexagon.Axis.fixed_vector]
  let splitOut := bruhat ++ [
    `QIso.Supplement.SimplyLaced.Model.outer, `QIso.Supplement.SimplyLaced.LocalData.outer,
    `QIso.Supplement.SimplyLaced.LocalData.small, `QIso.Supplement.Panels.Chambers.outer,
    `QIso.Supplement.Panels.Frame.Permutes.solvable, `QIso.Supplement.Hexagon.Opposition.outer]
  let splitOrder := bruhat ++ traceBound ++ [
    `QIso.Supplement.SimplyLaced.Model.power, `QIso.Supplement.SimplyLaced.LocalData.automorphisms,
    `QIso.Supplement.SimplyLaced.LocalData.order, `QIso.Supplement.SimplyLaced.LocalData.torus_bound,
    `QIso.Supplement.SimplyLaced.LocalData.count_cells, `QIso.Supplement.SimplyLaced.LocalData.upper_order,
    `QIso.Supplement.SimplyLaced.Form.unique_word, `QIso.Supplement.Panels.Chambers.index,
    `QIso.Supplement.Panels.Frame.Permutes.square_bound]
  let splitPair := axisModel ++ forkPair ++ upperTriangle ++ [
    `QIso.Supplement.SimplyLaced.Model.pair, `QIso.Supplement.SimplyLaced.Model.pinned,
    `QIso.Supplement.SimplyLaced.LocalData.entry, `QIso.Supplement.SimplyLaced.LocalData.roots,
    `QIso.Supplement.SimplyLaced.LocalData.bracket, `QIso.Supplement.SimplyLaced.Shape.entry,
    `QIso.Supplement.SimplyLaced.Shape.steps, `QIso.Supplement.SimplyLaced.Shape.fork]
  inspect `QIso.Supplement.SimplyLaced.Model.pair true splitPair
    (retired ++ external ++ [`QIso.Supplement.SimplyLaced.Model.power])
  inspect `QIso.Supplement.SimplyLaced.Model.outer true splitOut
    (noPanelShortcut ++ [`QIso.Supplement.SimplyLaced.Model.pair, `QIso.Supplement.SimplyLaced.Model.power])
  inspect `QIso.Supplement.SimplyLaced.Model.power true splitOrder
    (noPanelShortcut ++ [`QIso.Supplement.SimplyLaced.Model.pair, `QIso.Supplement.SimplyLaced.Model.outer,
      `QIso.Supplement.Fusion.Power.pair, `QIso.Supplement.Panels.Chambers.square])
  inspect `QIso.Supplement.SimplyLaced.Model.test true
    (splitOrder ++ [`QIso.Supplement.Fusion.Power.test]) noPanelShortcut
  inspect `QIso.Supplement.SimplyLaced.Model.component true
    (splitOrder ++ [`QIso.Supplement.Fusion.Power.component]) noPanelShortcut
  inspect `QIso.Supplement.SimplyLaced.Planes.mk true [
    `QIso.Supplement.SimplyLaced.A2.Pair, `QIso.Supplement.SimplyLaced.Form.Edge] (noForkFacts ++ [
    `QIso.Supplement.SimplyLaced.SimpleMaps, `QIso.Supplement.SimplyLaced.RankTwo,
    `QIso.Supplement.Panels.Frame])
  let planes := [
    `QIso.Supplement.SimplyLaced.Planes.maps, `QIso.Supplement.SimplyLaced.Planes.j,
    `QIso.Supplement.SimplyLaced.Planes.image, `QIso.Supplement.SimplyLaced.Planes.at_vertex,
    `QIso.Supplement.SimplyLaced.A2.Pair.vertex, `QIso.Supplement.SimplyLaced.A2.line_image,
    `QIso.Supplement.SimplyLaced.A2.left, `QIso.Supplement.SimplyLaced.A2.right,
    `QIso.Supplement.SimplyLaced.A2.left_x, `QIso.Supplement.SimplyLaced.A2.left_y,
    `QIso.Supplement.SimplyLaced.A2.right_x, `QIso.Supplement.SimplyLaced.A2.right_y,
    `QIso.Supplement.SimplyLaced.A2.Pair.test, `QIso.Supplement.SimplyLaced.A2.sides,
    `QIso.Supplement.SimplyLaced.A2.first, `QIso.Supplement.SimplyLaced.A2.last,
    `QIso.Supplement.SimplyLaced.A2.chain, `QIso.Supplement.SimplyLaced.A2.idle,
    `QIso.Supplement.SimplyLaced.A2.root, `QIso.Supplement.SimplyLaced.Shape.has_edge]
  inspect `QIso.Supplement.SimplyLaced.Planes.model true planes noForkFacts
  inspect `QIso.Supplement.SimplyLaced.Planes.explicit true
    (planes ++ [`QIso.Supplement.ExplicitModel]) (retired ++ external)
  inspect `QIso.Supplement.SimplyLaced.Planes.injective true (planes ++ localMaps) noForkFacts
  inspect `QIso.Supplement.SimplyLaced.Planes.pair true (planes ++ splitPair)
    (retired ++ external ++ [`QIso.Supplement.SimplyLaced.Model.power])
  inspect `QIso.Supplement.SimplyLaced.Planes.outer true (planes ++ splitOut)
    (noPanelShortcut ++ [`QIso.Supplement.SimplyLaced.Model.pair])
  inspect `QIso.Supplement.SimplyLaced.Planes.test true
    (planes ++ splitOrder ++ [`QIso.Supplement.SimplyLaced.Model.test]) noPanelShortcut
  inspect `QIso.Supplement.SimplyLaced.Planes.component true
    (planes ++ splitOrder ++ [`QIso.Supplement.SimplyLaced.Model.component]) noPanelShortcut
  let chamberOut := chamberLabels ++ [
    `QIso.Supplement.Hexagon.Covered.solvable, `QIso.Supplement.Hexagon.Axis.commutator_scalar,
    `QIso.Supplement.Hexagon.Gallery.outer, `QIso.Supplement.Hexagon.Gallery.solvable,
    `QIso.Supplement.Hexagon.Gallery.stabilizer_solvable, `QIso.Supplement.Hexagon.Gallery.scalar_step,
    `QIso.Supplement.Hexagon.Gallery.signs_fixed]
  let chamberBound := chamberLabels ++ [
    `QIso.Supplement.Hexagon.Gallery.estimate, `QIso.Supplement.Hexagon.Gallery.aut_size,
    `QIso.Supplement.Hexagon.Gallery.both_index, `QIso.Supplement.Hexagon.Gallery.orientation_index,
    `QIso.Supplement.Hexagon.Gallery.oriented_bound, `QIso.Supplement.Hexagon.Gallery.different,
    `QIso.Supplement.Hexagon.Gallery.count_signs, `QIso.Supplement.Hexagon.Gallery.order]
  inspect `QIso.Supplement.Hexagon.Covered.solvable true chamberOut (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Gallery.estimate true chamberBound (retired ++ external)
  let rootBounds := chamberBound ++ [
    `QIso.Supplement.Hexagon.RootModel.estimate, `QIso.Supplement.Hexagon.Gallery.powers,
    `QIso.Supplement.Hexagon.Gallery.regular, `QIso.Supplement.Hexagon.Gallery.bad_prime,
    `QIso.Supplement.Hexagon.Gallery.split_order, `QIso.Supplement.Hexagon.Gallery.cubic_order,
    `QIso.Supplement.Hexagon.field_width, `QIso.Supplement.Hexagon.TraceRoots.degree,
    `QIso.Supplement.Hexagon.TraceRoots.perfect, `QIso.Supplement.Hexagon.DoubleRoots.degree,
    `QIso.Supplement.Hexagon.RootPair.direction, `QIso.Supplement.Hexagon.RootPair.fixed,
    `QIso.Supplement.Shears.Direction.joint, `QIso.Supplement.Shears.Direction.doubled,
    `QIso.Supplement.Shears.Direction.moved, `QIso.Supplement.Shears.Direction.two_families,
    `QIso.Supplement.Shears.Direction.degree, `QIso.Supplement.Shears.visible_bound]
  let rootCost := rootBounds ++ [
    `QIso.Supplement.Hexagon.RootModel.component, `QIso.Supplement.Hexagon.Covered.inner_faithful,
    `QIso.Supplement.Hexagon.Gallery.faithful_conjugation, `QIso.Supplement.Hexagon.Gallery.trivial_inside,
    `QIso.Supplement.Hexagon.Gallery.inside_both]
  inspect `QIso.Supplement.Hexagon.RootModel.component true rootCost (retired ++ external)
  let stringCount := [
    `QIso.Supplement.Hexagon.Relations.opposite, `QIso.Supplement.Hexagon.Relations.distance,
    `QIso.Supplement.Hexagon.Relations.advance, `QIso.Supplement.Hexagon.Relations.multiplied,
    `QIso.Supplement.Hexagon.Relations.trim, `QIso.Supplement.Hexagon.Coroots.separates,
    `QIso.Supplement.Hexagon.Axis.separate, `QIso.Supplement.Hexagon.Axis.fixed_vector,
    `QIso.Supplement.Hexagon.Relations.upper, `QIso.Supplement.Hexagon.Relations.normalizes,
    `QIso.Supplement.Hexagon.Relations.collect, `QIso.Supplement.Hexagon.Relations.power,
    `QIso.Supplement.Hexagon.Relations.later, `QIso.Supplement.Hexagon.Reflections.reverse,
    `QIso.Supplement.Hexagon.Reflections.last, `QIso.Supplement.Hexagon.Reflections.stable,
    `QIso.Supplement.Hexagon.Reflections.ascent, `QIso.Supplement.Hexagon.Reflections.reverse_word,
    `QIso.Supplement.Hexagon.Coroots.root_torus, `QIso.Supplement.Hexagon.Gallery.product_card]
  let strings := stringCount ++ [
    `QIso.Supplement.Hexagon.Relations.gallery, `QIso.Supplement.Hexagon.Relations.strip,
    `QIso.Supplement.Hexagon.Coroots.tail_torus]
  inspect `QIso.Supplement.Hexagon.Relations.cardinal true stringCount (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Relations.covered true strings (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Relations.model true strings (retired ++ external)
  let actions := strings ++ [
    `QIso.Supplement.Hexagon.Relations.model, `QIso.Supplement.Hexagon.Apartment.regular,
    `QIso.Supplement.Hexagon.Apartment.realize_trace, `QIso.Supplement.Hexagon.Apartment.as_trace,
    `QIso.Supplement.Hexagon.Apartment.product, `QIso.Supplement.Hexagon.Apartment.coeff_smul,
    `QIso.Supplement.Hexagon.Apartment.coeff_add, `QIso.Supplement.Hexagon.Apartment.ratio_onto,
    `QIso.Supplement.Hexagon.Apartment.ratio_eq_one, `QIso.Supplement.Hexagon.Apartment.bz_of_cd,
    `QIso.Supplement.Hexagon.Apartment.cd_of_ez, `QIso.Supplement.Hexagon.Apartment.all_C,
    `QIso.Supplement.Hexagon.Apartment.change_D, `QIso.Supplement.Hexagon.Apartment.CE,
    `QIso.Supplement.Hexagon.Apartment.ce_odd, `QIso.Supplement.Hexagon.Apartment.separate,
    `QIso.Supplement.Hexagon.Apartment.additive_of_ce, `QIso.Supplement.Hexagon.Apartment.highest,
    `QIso.Supplement.Hexagon.Apartment.fix_ce, `QIso.Supplement.Hexagon.Apartment.move_E,
    `QIso.Supplement.Hexagon.Apartment.ce_iff_bd, `QIso.Supplement.Hexagon.Apartment.all_B,
    `QIso.Supplement.Hexagon.Apartment.ce_coeff, `QIso.Supplement.Hexagon.Apartment.bz_of_two,
    `QIso.Supplement.Hexagon.Apartment.additive_of_bz, `QIso.Supplement.Hexagon.Apartment.char_three,
    `QIso.Supplement.Hexagon.Apartment.BE, `QIso.Supplement.Hexagon.Apartment.b_one,
    `QIso.Supplement.Hexagon.Relations.coefficient, `QIso.Supplement.Hexagon.Relations.middle,
    `QIso.Supplement.Hexagon.Relations.narrow, `QIso.Supplement.Hexagon.Relations.reflected,
    `QIso.Supplement.Hexagon.reflected_commutator, `QIso.Supplement.Hexagon.Relations.unique,
    `QIso.Supplement.Hexagon.Relations.collect_segment, `QIso.Supplement.Hexagon.Apartment.action,
    `QIso.Supplement.Hexagon.TraceRoots.of_three, `QIso.Supplement.Hexagon.SumLaw.pair]
  let products := actions ++ [
    `QIso.Supplement.Hexagon.Apartment.additive_of_cd, `QIso.Supplement.Hexagon.Orientation.criterion,
    `QIso.Supplement.Hexagon.Orientation.preserve_A, `QIso.Supplement.Hexagon.Orientation.preserve_E,
    `QIso.Supplement.Hexagon.Orientation.leading, `QIso.Supplement.Hexagon.Orientation.start_E,
    `QIso.Supplement.Hexagon.Orientation.unique_E, `QIso.Supplement.Hexagon.Relations.extreme]
  inspect `QIso.Supplement.Hexagon.Relations.cubic_explicit true (products ++ [
    `QIso.Supplement.Hexagon.Relations.cubic_model, `QIso.Supplement.Hexagon.Apartment.triality,
    `QIso.Supplement.Hexagon.Apartment.triality_data, `QIso.Supplement.Hexagon.Apartment.nonzero_cd,
    `QIso.Supplement.Hexagon.Relations.cube_card]) (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Relations.split_explicit true (products ++ [
    `QIso.Supplement.Hexagon.Relations.split_model, `QIso.Supplement.Hexagon.Apartment.split,
    `QIso.Supplement.Hexagon.Apartment.split_data, `QIso.Supplement.Hexagon.Apartment.reversed,
    `QIso.Supplement.Hexagon.Apartment.reversed_shear, `QIso.Supplement.Hexagon.Apartment.reversed_formula,
    `QIso.Supplement.Hexagon.Apartment.onto_cube, `QIso.Supplement.Hexagon.Apartment.doubled,
    `QIso.Supplement.Hexagon.Apartment.both, `QIso.Supplement.Hexagon.Apartment.act_B,
    `QIso.Supplement.Hexagon.Apartment.act_A, `QIso.Supplement.Hexagon.Apartment.AC,
    `QIso.Supplement.Hexagon.Apartment.a_one, `QIso.Supplement.Hexagon.Apartment.split_ratio]) (retired ++ external)
  let positiveOrder := [
    `QIso.Supplement.Hexagon.PositiveOrder.relations, `QIso.Supplement.Hexagon.PositiveOrder.forward_bracket,
    `QIso.Supplement.Hexagon.PositiveOrder.intersection, `QIso.Supplement.Hexagon.PositiveOrder.divide,
    `QIso.Supplement.Hexagon.PositiveOrder.cut, `QIso.Supplement.Hexagon.PositiveOrder.normalizes,
    `QIso.Supplement.Hexagon.PositiveOrder.one_normalizer, `QIso.Supplement.Hexagon.normalizer_witness,
    `QIso.Supplement.Hexagon.PositiveOrder.factor, `QIso.Supplement.Hexagon.PositiveOrder.exact_step,
    `QIso.Supplement.Hexagon.PositiveOrder.ends, `QIso.Supplement.Hexagon.PositiveOrder.decreasing,
    `QIso.Supplement.Hexagon.PositiveOrder.lower, `QIso.Supplement.Hexagon.PositiveOrder.inject,
    `QIso.Supplement.Hexagon.PositiveOrder.separate, `QIso.Supplement.Hexagon.PositiveOrder.first,
    `QIso.Supplement.Hexagon.PositiveOrder.primary, `QIso.Supplement.Hexagon.Coroots.even_weight,
    `QIso.Supplement.Hexagon.Axis.separate]
  let galleryOrder := positiveOrder ++ [
    `QIso.Supplement.Hexagon.Gallery.order_input, `QIso.Supplement.Hexagon.Gallery.all_roots,
    `QIso.Supplement.Hexagon.Gallery.leading_roots, `QIso.Supplement.Hexagon.Gallery.reflection_data,
    `QIso.Supplement.Hexagon.Gallery.divides]
  inspect `QIso.Supplement.Hexagon.PositiveOrder.relations true positiveOrder (retired ++ external ++ [
    `QIso.Supplement.Hexagon.Relations.gallery, `QIso.Supplement.Hexagon.Relations.cardinal,
    `QIso.Supplement.Hexagon.Relations.unique, `QIso.Supplement.Hexagon.Relations.collect,
    `QIso.Supplement.Hexagon.Relations.trim])
  inspect `QIso.Supplement.Hexagon.Gallery.positive_unique true (galleryOrder ++ stringCount)
    (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Gallery.cubic_explicit true (galleryOrder ++ products)
    (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Gallery.split_explicit true (galleryOrder ++ products)
    (retired ++ external)
  let hexagonSimple := galleryOrder ++ [
    `QIso.Supplement.Hexagon.Apartment.nonabelian, `QIso.Supplement.Hexagon.Apartment.simple,
    `QIso.Supplement.Hexagon.Apartment.odd_kernel, `QIso.Supplement.Hexagon.Apartment.even_kernel,
    `QIso.Supplement.Hexagon.Apartment.span, `QIso.Supplement.Hexagon.Apartment.long_kills,
    `QIso.Supplement.Hexagon.Apartment.short_kills, `QIso.Supplement.Hexagon.Apartment.kill_sign,
    `QIso.Supplement.Hexagon.Apartment.short_fixed, `QIso.Supplement.Hexagon.Apartment.short_zero,
    `QIso.Supplement.Hexagon.Apartment.reciprocal, `QIso.Supplement.Hexagon.Apartment.from_short,
    `QIso.Supplement.Hexagon.Apartment.from_long, `QIso.Supplement.Hexagon.Apartment.bz_of_two,
    `QIso.Supplement.Hexagon.Apartment.BE, `QIso.Supplement.Hexagon.Gallery.identify_turn,
    `QIso.Supplement.Hexagon.Gallery.kill_turn, `QIso.Supplement.Hexagon.Gallery.dropped,
    `QIso.Supplement.Hexagon.Gallery.trivial_inside, `QIso.Supplement.Hexagon.Gallery.inside_both,
    `QIso.Supplement.Hexagon.Gallery.diagonal, `QIso.Supplement.Hexagon.Gallery.polar,
    `QIso.Supplement.Hexagon.Gallery.has_negative, `QIso.Supplement.Hexagon.Gallery.image_primary,
    `QIso.Supplement.Hexagon.Axis.fourth, `QIso.Supplement.Hexagon.Axis.third,
    `QIso.Supplement.Hexagon.p_image]
  inspect `QIso.Supplement.Hexagon.Gallery.split_simple true hexagonSimple (retired ++ external)
  inspect `QIso.Supplement.Hexagon.Gallery.cubic_simple true hexagonSimple (retired ++ external)
  let suzukiPair := [
    `QIso.Supplement.Suzuki.generators, `QIso.Supplement.Ovoid.seed,
    `QIso.Supplement.Suzuki.first, `QIso.Supplement.Suzuki.fill,
    `QIso.Supplement.Suzuki.U_square, `QIso.Supplement.Suzuki.wt_onto,
    `QIso.Supplement.Ovoid.flip_torus, `QIso.Supplement.Suzuki.reverse_norm,
    `QIso.Supplement.Suzuki.Image.pair, `QIso.Supplement.Suzuki.short_eq,
    `QIso.Supplement.Ovoid.squares]
  let suzukiSimple := [
    `QIso.Supplement.Suzuki.simple, `QIso.Supplement.Suzuki.regular_square,
    `QIso.Supplement.Ovoid.square_word, `QIso.Supplement.Suzuki.square_surjective,
    `QIso.Supplement.Ovoid.simple, `QIso.Supplement.Ovoid.kill_squares,
    `QIso.Supplement.Ovoid.affine_image, `QIso.Supplement.Ovoid.image_square,
    `QIso.Supplement.Ovoid.kill_roots, `QIso.Supplement.Ovoid.commutators,
    `QIso.Supplement.Ovoid.kill_flip, `QIso.Supplement.Ovoid.short_all]
  inspect `QIso.Supplement.Suzuki.Image.simple true suzukiSimple (retired ++ external)
  inspect `QIso.Supplement.Suzuki.Image.nonabelian true [`QIso.Supplement.Ovoid.noncommuting] (retired ++ external)
  let suzukiAction := suzukiSimple ++ [
    `QIso.Supplement.Suzuki.pair, `QIso.Supplement.Suzuki.Scales.rigid,
    `QIso.Supplement.Suzuki.Scales.axes, `QIso.Supplement.Suzuki.Scales.leading,
    `QIso.Supplement.Suzuki.scales, `QIso.Supplement.Ovoid.Pairing.invariant,
    `QIso.Supplement.Ovoid.Pairing.flip_kernel, `QIso.Supplement.Suzuki.reverse_gap,
    `QIso.Supplement.Suzuki.translate_gap, `QIso.Supplement.Suzuki.rigid,
    `QIso.Supplement.Suzuki.Fixed.scalar, `QIso.Supplement.Suzuki.Fixed.central_zero,
    `QIso.Supplement.Suzuki.wt_not_add, `QIso.Supplement.RootAction.order,
    `QIso.Supplement.RootAction.moves, `QIso.Supplement.RootAction.first_iff,
    `QIso.Supplement.RootAction.inner, `QIso.Supplement.RootAction.normalizer,
    `QIso.Supplement.RootAction.index, `QIso.Supplement.Unital.determined]
  let suzukiOut := suzukiAction ++ [
    `QIso.Supplement.Suzuki.Image.outer, `QIso.Supplement.Suzuki.solvable,
    `QIso.Supplement.RootAction.solvable, `QIso.Supplement.RootAction.abelian,
    `QIso.Supplement.Unital.to_outer]
  let suzukiBounds := suzukiAction ++ [
    `QIso.Supplement.Suzuki.Image.estimate, `QIso.Supplement.Suzuki.bound,
    `QIso.Supplement.Suzuki.degree, `QIso.Supplement.RootAction.automorphisms,
    `QIso.Supplement.RootAction.count, `QIso.Supplement.Index.Linear.support_bound]
  let reePair := [
    `QIso.Supplement.Ree.generators, `QIso.Supplement.Ree.Lift.all,
    `QIso.Supplement.Ree.center, `QIso.Supplement.Ovoid.generate,
    `QIso.Supplement.Ree.short_eq, `QIso.Supplement.Ree.sign_short,
    `QIso.Supplement.Ovoid.squares, `QIso.Supplement.Ree.no_root,
    `QIso.Supplement.Ree.Image.pair]
  let reeSimple := [
    `QIso.Supplement.Ree.simple, `QIso.Supplement.Ree.regular_square,
    `QIso.Supplement.Ree.unit_word, `QIso.Supplement.Ree.middle_kernel,
    `QIso.Supplement.Ovoid.simple, `QIso.Supplement.Ovoid.kill_squares,
    `QIso.Supplement.Ovoid.affine_image, `QIso.Supplement.Ovoid.image_square,
    `QIso.Supplement.Ovoid.kill_roots, `QIso.Supplement.Ovoid.commutators,
    `QIso.Supplement.Ovoid.kill_flip, `QIso.Supplement.Ovoid.short_all]
  inspect `QIso.Supplement.Ree.Image.simple true reeSimple (retired ++ external)
  inspect `QIso.Supplement.Ree.Image.nonabelian true [`QIso.Supplement.Ovoid.noncommuting] (retired ++ external)
  let reeAction := reeSimple ++ [
    `QIso.Supplement.Ree.pair, `QIso.Supplement.Ree.Scales.rigid,
    `QIso.Supplement.Ree.Scales.middle_weight, `QIso.Supplement.Ree.Scales.no_exchange,
    `QIso.Supplement.Ree.Line.axes, `QIso.Supplement.Ree.Binomial.thin,
    `QIso.Supplement.Ree.norm_eq_zero, `QIso.Supplement.Ree.reverse_norm,
    `QIso.Supplement.Ovoid.Pairing.invariant, `QIso.Supplement.Ovoid.Pairing.flip_kernel,
    `QIso.Supplement.Ree.rigid, `QIso.Supplement.Ree.Fixed.scalar,
    `QIso.Supplement.RootAction.moves, `QIso.Supplement.RootAction.normalizer,
    `QIso.Supplement.RootAction.index, `QIso.Supplement.Unital.determined]
  let reeOut := reeAction ++ [
    `QIso.Supplement.Ree.Image.outer, `QIso.Supplement.Ree.solvable,
    `QIso.Supplement.RootAction.solvable, `QIso.Supplement.RootAction.abelian,
    `QIso.Supplement.Unital.to_outer]
  let reeBounds := reeAction ++ [
    `QIso.Supplement.Ree.Image.estimate, `QIso.Supplement.Ree.bound,
    `QIso.Supplement.Ree.degree, `QIso.Supplement.Ree.direction,
    `QIso.Supplement.Ree.high_units, `QIso.Supplement.Ree.conjugate,
    `QIso.Supplement.Shears.Direction.degree, `QIso.Supplement.Shears.Direction.distinguish,
    `QIso.Supplement.Shears.separate, `QIso.Supplement.Shears.Direction.transport,
    `QIso.Supplement.Shears.Direction.detects, `QIso.Supplement.Shears.Direction.labels,
    `QIso.Supplement.Shears.visible_bound, `QIso.Supplement.Shears.fraction,
    `QIso.Supplement.Index.character_count, `QIso.Supplement.RootAction.automorphisms,
    `QIso.Supplement.RootAction.count]
  inspect `QIso.Supplement.Ree.Image.pair true reePair (retired ++ external)
  inspect `QIso.Supplement.Ree.Image.outer true reeOut (retired ++ external)
  inspect `QIso.Supplement.Ree.Image.estimate true reeBounds (retired ++ external)
  inspect `QIso.Supplement.Suzuki.Image.pair true suzukiPair (retired ++ external)
  inspect `QIso.Supplement.Suzuki.Image.outer true suzukiOut (retired ++ external)
  inspect `QIso.Supplement.Suzuki.Image.estimate true suzukiBounds (retired ++ external)
  inspect `QIso.Supplement.PairInput.full true (splitPair ++ mixedPath ++ pinnedPair ++ suzukiPair ++ reePair ++ [`QIso.Supplement.ClassicalFrom.generators])
    (retired ++ [`QIso.Supplement.OrderInput, `QIso.Supplement.SchreierInput])
  let altOut := [`QIso.Supplement.AltAction.series, `QIso.Supplement.AltAction.series_short,
    `QIso.Supplement.AltAction.squares, `QIso.Supplement.AltAction.alternatives,
    `QIso.Supplement.AltAction.compare_two, `QIso.Supplement.AltAction.compare_large,
    `QIso.Supplement.AltAction.repeated, `QIso.Supplement.AltAction.Family.common,
    `QIso.Supplement.AltAction.Family.letters, `QIso.Supplement.AltAction.Via.commutator]
  let classicalOut := [`QIso.Supplement.Outer.classical_five, `QIso.Supplement.Faces.second,
    `QIso.Supplement.Faces.index, `QIso.Supplement.Faces.relative, `QIso.Supplement.Faces.count,
    `QIso.Supplement.Faces.Label.matches, `QIso.Supplement.Faces.coatom, `QIso.Supplement.Faces.two,
    `QIso.Supplement.Faces.among_three, `QIso.Supplement.Faces.outside_pair,
    `QIso.Supplement.Faces.index_range, `QIso.Supplement.Faces.split_swing,
    `QIso.Supplement.Recognition.PolarRange.spare, `QIso.Supplement.Recognition.PolarRange.complement,
    `QIso.Supplement.Isometry.separated_range, `QIso.Supplement.LowPolar.split_pair,
    `QIso.Supplement.AffinePolar.Models.carries, `QIso.Supplement.AffinePolar.Models.full,
    `QIso.Supplement.Simplicity.seeing, `QIso.Supplement.Recognition.index_step,
    `QIso.Supplement.Recognition.sweep_step, `QIso.Supplement.Recognition.sweep_bound,
    `QIso.Supplement.Recognition.partners, `QIso.Supplement.Recognition.opposite_test,
    `QIso.Supplement.Recognition.tangent, `QIso.Supplement.FullDegree.binary_zero,
    `QIso.Supplement.Recognition.free_scalar, `QIso.Supplement.Isometry.separated,
    `QIso.Supplement.Outer.classical_series, `QIso.Supplement.Realization.generators,
    `QIso.Supplement.Outer.direct_series, `QIso.Supplement.Outer.field_comm,
    `QIso.Supplement.Outer.fixed_pairing, `QIso.Supplement.Outer.Implements.multiplier,
    `QIso.Supplement.Outer.fixed_refinement, `QIso.Supplement.Outer.invariant_zero,
    `QIso.Supplement.Outer.By.inner, `QIso.Supplement.Outer.derived_outer]
  inspect `QIso.Supplement.AltAction.pair true pairs (retired ++ external)
  inspect `QIso.Supplement.AltAction.solvable true altOut (retired ++ external)
  inspect `QIso.Supplement.Outer.classical_solvable true classicalOut (retired ++ external)
  let powers := [`QIso.Supplement.Orders.scalar_powers, `QIso.Supplement.Orders.proportional,
    `QIso.Supplement.Orders.center_units, `QIso.Supplement.Orders.multiples, `QIso.Supplement.Orders.projective_element,
    `QIso.Supplement.Orders.small]
  let smallSL := [`QIso.Supplement.OrderTest.linear, `QIso.Supplement.OrderTest.long,
    `QIso.Supplement.SL.long_element, `QIso.Supplement.SL.detected, `QIso.Supplement.SL.image_order]
  inspect `QIso.Supplement.OrderTest.bound true powers (retired ++ external)
  inspect `QIso.Supplement.SLImage.split true smallSL (retired ++ external)
  let tests := powers ++ smallSL ++ [`QIso.Supplement.OrderTest.bound, `QIso.Supplement.SLImage.split]
  inspect `QIso.Supplement.ExtendedNatural.classical_quotient true
    [`QIso.Supplement.compare_images, `QIso.Supplement.extension_irreducible,
      `QIso.Supplement.centralQuotient] (retired ++ external)
  inspect `QIso.Supplement.RepresentationInput.bound true
    [`QIso.Supplement.ExtendedNatural.classical_quotient, `QIso.Supplement.LinearOrderInput]
    (retired ++ [`QIso.Supplement.LinearOrderInput.full])
  inspect `QIso.Supplement.LinearOrderInput.full true
    (tests ++ [`QIso.Supplement.LinearOrderInput, `QIso.Supplement.RepresentationInput])
    (retired ++ [`QIso.Supplement.RepresentationInput.bound])
  let quotient := [`QIso.Supplement.SL.projective, `QIso.Supplement.SL.projective_size,
    `QIso.Supplement.SL.degree, `QIso.Supplement.SL.det_model, `QIso.Supplement.SL.coordinates,
    `QIso.Supplement.SL.kernel, `QIso.Supplement.SL.central, `QIso.Supplement.SL.align,
    `QIso.Supplement.SL.orbit, `QIso.Supplement.SL.Along.commutes,
    `QIso.Supplement.Recognition.projective_step, `QIso.Supplement.central_kernel,
    `QIso.Supplement.SL.derived, `QIso.Supplement.special_derived_of]
  inspect `QIso.Supplement.SLImage.projective true quotient (retired ++ external)
  let projectiveLine := [`QIso.Supplement.ProjectiveLine.match_points,
    `QIso.Supplement.ProjectiveLine.translations, `QIso.Supplement.ProjectiveLine.Chart.normalized,
    `QIso.Supplement.ProjectiveLine.Chart.interchange, `QIso.Supplement.ProjectiveLine.Chart.affine,
    `QIso.Supplement.ProjectiveLine.translation_law, `QIso.Supplement.ProjectiveLine.square_law,
    `QIso.Supplement.ProjectiveLine.field, `QIso.Supplement.SL.difference,
    `QIso.Supplement.ProjectiveLine.Chart.covers, `QIso.Supplement.faithful_lines]
  inspect `QIso.Supplement.ProjectiveLine.direct true projectiveLine (retired ++ external)
  let linQuot := quotient ++ [`QIso.Supplement.special_derived,
    `QIso.Supplement.Outer.ordinary_realizations, `QIso.Supplement.Realization.linear_case,
    `QIso.Supplement.Recognition.ordinary_minimal, `QIso.Supplement.Realization.dual_generated,
    `QIso.Supplement.Recognition.ordinary_lt, `QIso.Supplement.Realization.simultaneous_outside,
    `QIso.Supplement.Realization.Compatible.sum, `QIso.Supplement.Realization.triangle_sum]
  let linOut := linQuot ++ projectiveLine ++ [`QIso.Supplement.Outer.ordinary_series,
    `QIso.Supplement.Outer.linear_series, `QIso.Supplement.SLImage.projective,
    `QIso.Supplement.ProjectiveLine.direct, `QIso.Supplement.Outer.line_series,
    `QIso.Supplement.Outer.transport]
  inspect `QIso.Supplement.SLImage.solvable true linOut (retired ++ external)
  let ordinary := [`QIso.Supplement.Index.Linear.projective_degree,
    `QIso.Supplement.Index.Linear.support_bound, `QIso.Supplement.Index.Linear.degree,
    `QIso.Supplement.Index.Linear.incidence, `QIso.Supplement.Index.Linear.move_blocks,
    `QIso.Supplement.Index.Linear.free, `QIso.Supplement.Index.Linear.single,
    `QIso.Supplement.Index.Linear.double, `QIso.Supplement.Index.Linear.common_axis,
    `QIso.Supplement.Index.Linear.offsets, `QIso.Supplement.Index.Linear.axis_offset,
    `QIso.Supplement.Index.Linear.impossible, `QIso.Supplement.Index.binary_margin,
    `QIso.Supplement.Index.projective_matrices, `QIso.Supplement.Index.field_units,
    `QIso.Supplement.Index.linear_order, `QIso.Supplement.Index.ordinary_bound]
  inspect `QIso.Supplement.LinearImage.order true (linQuot ++ ordinary) (retired ++ external)
  let shortCosts := [`QIso.Supplement.Index.low_bits, `QIso.Supplement.Index.small_cost,
    `QIso.Supplement.Index.at_most_six, `QIso.Supplement.Index.line_log,
    `QIso.Supplement.Index.short_log, `QIso.Supplement.Index.Linear.projective_lower,
    `QIso.Supplement.Index.line_lower, `QIso.Supplement.Index.Linear.two_copies,
    `QIso.Supplement.Index.affine_relations, `QIso.Supplement.LinearImage.order,
    `QIso.Supplement.LinearImage.projective, `QIso.Supplement.ProjectiveLine.direct]
  inspect `QIso.Supplement.SLImage.order true
    (linQuot ++ ordinary ++ shortCosts ++ projectiveLine) (retired ++ external)
  let sizes := ordinary ++ [`QIso.Supplement.Index.support_bound, `QIso.Supplement.Index.character_count,
    `QIso.Supplement.Index.find, `QIso.Supplement.Index.two_of_set, `QIso.Supplement.Index.transport,
    `QIso.Supplement.FullDegree.gain, `QIso.Supplement.FullDegree.split,
    `QIso.Supplement.FullDegree.shell_bound, `QIso.Supplement.FullDegree.visible,
    `QIso.Supplement.FullDegree.orbit, `QIso.Supplement.FullDegree.lower,
    `QIso.Supplement.FullDegree.cover, `QIso.Supplement.FullDegree.coefficient,
    `QIso.Supplement.FullDegree.central_commutator, `QIso.Supplement.FullDegree.dual,
    `QIso.Supplement.FullDegree.reach, `QIso.Supplement.FullDegree.class_two,
    `QIso.Supplement.FullDegree.exists_param, `QIso.Supplement.Index.Isometric.count_chart,
    `QIso.Supplement.FullDegree.binary_shell, `QIso.Supplement.FullDegree.connected,
    `QIso.Supplement.FullDegree.simultaneous, `QIso.Supplement.Simplicity.at_pivot,
    `QIso.Supplement.PolarIndex.pair,
    `QIso.Supplement.Index.Columns.return_pivot, `QIso.Supplement.Index.Cross.lift_row, `QIso.Supplement.Index.Isometric.Axes.paired,
    `QIso.Supplement.Index.Isometric.Axes.central, `QIso.Supplement.Index.double_bound,
    `QIso.Supplement.Index.form_order, `QIso.Supplement.Index.triangular,
    `QIso.Supplement.Index.similitudes, `QIso.Supplement.Index.graph_cost,
    `QIso.Supplement.Index.field_units, `QIso.Supplement.Index.polar_units,
    `QIso.Supplement.Index.ten_log, `QIso.Supplement.Index.ten_order,
    `QIso.Supplement.Index.nonbinary_bound, `QIso.Supplement.Index.mixed_log,
    `QIso.Supplement.Index.seven_log, `QIso.Supplement.Index.compare_powers,
    `QIso.Supplement.SmallDegree.seven_three, `QIso.Supplement.SmallDegree.narrow,
    `QIso.Supplement.SmallDegree.counting, `QIso.Supplement.SmallDegree.restrict,
    `QIso.Supplement.FullDegree.nonbinary, `QIso.Supplement.SmallDegree.binary,
    `QIso.Supplement.Index.faithful_quotient, `QIso.Supplement.Index.moved,
    `QIso.Supplement.Index.short_orbits, `QIso.Supplement.Index.Root.support_size,
    `QIso.Supplement.FullDegree.shell_support, `QIso.Supplement.FullDegree.move_support,
    `QIso.Supplement.SmallDegree.unique, `QIso.Supplement.SmallDegree.scalar,
    `QIso.Supplement.SmallDegree.index_bound, `QIso.Supplement.SmallDegree.included,
    `QIso.Supplement.SmallDegree.saturated, `QIso.Supplement.SmallDegree.capacity,
    `QIso.Supplement.SmallDegree.six, `QIso.Supplement.SmallDegree.three_space,
    `QIso.Supplement.SmallDegree.marked_large, `QIso.Supplement.SmallDegree.marked,
    `QIso.Supplement.SmallDegree.roots, `QIso.Supplement.SmallDegree.flat_large,
    `QIso.Supplement.SmallDegree.flat, `QIso.Supplement.SmallDegree.change,
    `QIso.Supplement.SmallDegree.refinements, `QIso.Supplement.SmallDegree.eight_marked,
    `QIso.Supplement.Index.last_plane, `QIso.Supplement.Index.triangular_until,
    `QIso.Supplement.Index.model_bound, `QIso.Supplement.Outer.realizations,
    `QIso.Supplement.Outer.Implements.multiplier]
  inspect `QIso.Supplement.ClassicalFrom.order true sizes (retired ++ external)
  inspect `QIso.Supplement.FiveDegree.degree true
    [`QIso.Supplement.FiveDegree.ordinary, `QIso.Supplement.FiveDegree.twisted,
    `QIso.Supplement.FiveDegree.prime_rows, `QIso.Supplement.FiveDegree.supported_label,
    `QIso.Supplement.FiveDegree.stability, `QIso.Supplement.FiveDegree.restrictions,
    `QIso.Supplement.FiveDegree.compare_restrictions, `QIso.Supplement.FiveDegree.single_mass,
    `QIso.Supplement.FiveDegree.double_mass, `QIso.Supplement.FiveDegree.half,
    `QIso.Supplement.FiveDegree.row_total, `QIso.Supplement.FiveDegree.crossed,
    `QIso.Supplement.FiveDegree.pair_bound, `QIso.Supplement.FiveDegree.two_levels,
    `QIso.Supplement.SmallDegree.one_level, `QIso.Supplement.FullDegree.connected,
    `QIso.Supplement.FullDegree.one_pivot, `QIso.Supplement.FullDegree.relocate,
    `QIso.Supplement.SmallDegree.level_floor] (retired ++ external)
  inspect `QIso.Supplement.FiveDegree.thin_five true
    [`QIso.Supplement.FiveDegree.axis_order, `QIso.Supplement.SmallDegree.peel_level,
     `QIso.Supplement.SmallDegree.singular_count] (retired ++ external)
  let unitaryAction := [
    `QIso.Supplement.Unital.Frame.equal, `QIso.Supplement.Unital.Frame.scalar_map,
    `QIso.Supplement.Unital.Frame.norm_one, `QIso.Supplement.Unital.Frame.cube_weight,
    `QIso.Supplement.Unital.Frame.commutes, `QIso.Supplement.Unital.Frame.respects,
    `QIso.Supplement.Unital.RootGroup.comm_onto, `QIso.Supplement.Unital.rigid,
    `QIso.Supplement.Unital.pair_eq, `QIso.Supplement.Unital.Frame.diagonal_onto,
    `QIso.Supplement.Unital.Frame.orbit, `QIso.Supplement.Unital.Frame.fixes_iff,
    `QIso.Supplement.Unital.Frame.coprime, `QIso.Supplement.Unital.Frame.central_free,
    `QIso.Supplement.Unital.Frame.mem_iff, `QIso.Supplement.Unital.Frame.translations_order,
    `QIso.Supplement.RankOne.torus_injective
  ]
  inspect `QIso.Supplement.Unital.Image.outer true (unitaryAction ++ [
    `QIso.Supplement.Unital.Frame.outer,
    `QIso.Supplement.Unital.to_outer, `QIso.Supplement.Unital.solvable_pair,
    `QIso.Supplement.Unital.Frame.abelian, `QIso.Supplement.Unital.derived_fix
  ]) (retired ++ external)
  let fourAction := [
    `QIso.Supplement.RankTwo.Image.outer, `QIso.Supplement.RankTwo.index,
    `QIso.Supplement.Faces.index_range, `QIso.Supplement.Faces.split_swing,
    `QIso.Supplement.AffinePolar.scalar_axis, `QIso.Supplement.AffinePolar.Fixed.on_plane,
    `QIso.Supplement.AffinePolar.balanced, `QIso.Supplement.Recognition.PolarRange.short
  ]
  let binaryAction := [
    `QIso.Supplement.BinaryFour.alternating, `QIso.Supplement.BinaryFour.derived,
    `QIso.Supplement.BinaryFour.symmetric, `QIso.Supplement.BinaryFour.upper,
    `QIso.Supplement.BinaryFour.onto, `QIso.Supplement.BinaryFour.transposition,
    `QIso.Supplement.BinaryFour.pairing, `QIso.Supplement.BinaryFour.same_plane,
    `QIso.Supplement.BinaryFour.no_shift, `QIso.Supplement.BinaryFour.Lifts.unique
  ]
  inspect `QIso.Supplement.BinaryFour.alternating true binaryAction.tail (retired ++ external)
  inspect `QIso.Supplement.RankTwo.Image.outer true fourAction.tail (retired ++ external)
  let classicalSchreier := fourAction ++ binaryAction ++ [
    `QIso.Supplement.ClassicalFrom.outer, `QIso.Supplement.ClassicalFrom.reduced,
    `QIso.Supplement.Unital.Image.outer, `QIso.Supplement.LowPolar.outside_linear,
    `QIso.Supplement.ClassicalFrom.solvable, `QIso.Supplement.SLImage.solvable,
    `QIso.Supplement.AltAction.solvable
  ]
  inspect `QIso.Supplement.ClassicalFrom.outer true classicalSchreier (retired ++ external)
  inspect `QIso.Supplement.SchreierInput.full true (splitOut ++ panelOut ++ chamberOut ++ suzukiOut ++ reeOut ++ classicalSchreier)
    (retired ++ [`QIso.Supplement.OrderInput, `QIso.Supplement.PairInput])
  let fourOrder := [
    `QIso.Supplement.RankTwo.Image.component, `QIso.Supplement.RankTwo.symplectic,
    `QIso.Supplement.RankTwo.degree, `QIso.Supplement.RankTwo.cost,
    `QIso.Supplement.RankTwo.product, `QIso.Supplement.RankTwo.apart,
    `QIso.Supplement.RankTwo.fourth, `QIso.Supplement.RankTwo.torus,
    `QIso.Supplement.RankTwo.linear, `QIso.Supplement.RankTwo.complement,
    `QIso.Supplement.RankTwo.cross, `QIso.Supplement.RankTwo.bound,
    `QIso.Supplement.SmallDegree.family_size, `QIso.Supplement.FullDegree.exists_param_range,
    `QIso.Supplement.RankTwo.unitary, `QIso.Supplement.RankTwo.unitary_degree,
    `QIso.Supplement.RankTwo.unitary_log, `QIso.Supplement.RankTwo.unitary_order,
    `QIso.Supplement.RankTwo.matrices, `QIso.Supplement.RankTwo.remove_scalars,
    `QIso.Supplement.RankTwo.isometries, `QIso.Supplement.RankTwo.plane,
    `QIso.Supplement.RankTwo.endpoints, `QIso.Supplement.RankTwo.square_le,
    `QIso.Supplement.Index.fixed_multipliers, `QIso.Supplement.FiveDegree.fixed_units,
    `QIso.Supplement.FiveDegree.field_bound, `QIso.Supplement.Unital.RootGroup.moving,
    `QIso.Supplement.Unital.RootGroup.dilations, `QIso.Supplement.Unital.RootGroup.parameter,
    `QIso.Supplement.Unital.RootGroup.comm_onto, `QIso.Supplement.Unital.RootGroup.translations_order,
    `QIso.Supplement.Unital.Pairing.moved, `QIso.Supplement.Unital.Pairing.index_bound_over]
  inspect `QIso.Supplement.RankTwo.Image.component true fourOrder (retired ++ external)
  let unitaryOrder := [
    `QIso.Supplement.Unital.Image.component, `QIso.Supplement.Unital.cost,
    `QIso.Supplement.Unital.Frame.count, `QIso.Supplement.Unital.Frame.few,
    `QIso.Supplement.Unital.pair_bound, `QIso.Supplement.Unital.count_fix,
    `QIso.Supplement.Unital.Frame.degree, `QIso.Supplement.Unital.RootGroup.moving,
    `QIso.Supplement.Unital.RootGroup.dilations, `QIso.Supplement.Unital.RootGroup.parameter,
    `QIso.Supplement.Unital.Pairing.moved, `QIso.Supplement.Unital.Pairing.orbit_bound,
    `QIso.Supplement.Unital.Pairing.index_bound_over, `QIso.Supplement.Unital.Pairing.radical,
    `QIso.Supplement.Unital.Pairing.isotropic_over
  ]
  let smallClassical := [
    `QIso.Supplement.FiveDegree.bound, `QIso.Supplement.FiveDegree.degree,
    `QIso.Supplement.FiveDegree.prime_log, `QIso.Supplement.FiveDegree.odd_log,
    `QIso.Supplement.FiveDegree.nine_log, `QIso.Supplement.FiveDegree.twist_log,
    `QIso.Supplement.FiveDegree.quartic_log, `QIso.Supplement.FiveDegree.quartic_order,
    `QIso.Supplement.FiveDegree.width_square, `QIso.Supplement.FiveDegree.odd_size,
    `QIso.Supplement.FiveDegree.thin_five, `QIso.Supplement.FiveDegree.quadratic_field,
    `QIso.Supplement.Index.field_labels, `QIso.Supplement.SmallDegree.peel_nonzero,
    `QIso.Supplement.ClassicalFrom.component, `QIso.Supplement.ClassicalFrom.order_bound,
    `QIso.Supplement.Index.low_model, `QIso.Supplement.Index.small_action,
    `QIso.Supplement.Index.factorial_bits, `QIso.Supplement.SmallDegree.six_four,
    `QIso.Supplement.SmallDegree.six_other, `QIso.Supplement.SmallDegree.narrow_four,
    `QIso.Supplement.SmallDegree.flat_directions, `QIso.Supplement.SmallDegree.new_label,
    `QIso.Supplement.SmallDegree.detected, `QIso.Supplement.SmallDegree.crossing,
    `QIso.Supplement.SmallDegree.direction_count, `QIso.Supplement.SmallDegree.one_direction,
    `QIso.Supplement.SmallDegree.cut, `QIso.Supplement.SmallDegree.difference_nonzero]
  inspect `QIso.Supplement.ClassicalFrom.component true (smallClassical ++ sizes)
    (retired ++ external)
  inspect `QIso.Supplement.OrderInput.full true (splitOrder ++ [`QIso.Supplement.SimplyLaced.Model.component] ++ rootCost ++ suzukiBounds ++ reeBounds ++ [`QIso.Supplement.Suzuki.Image.component,
    `QIso.Supplement.Ree.Image.component] ++ fourOrder ++ unitaryAction ++ unitaryOrder ++ smallClassical ++ sizes ++ shortCosts ++ projectiveLine ++ primitive ++ [
    `QIso.Supplement.OrderInput, `QIso.Supplement.OrderInput.components,
    `QIso.Supplement.SLImage.order, `QIso.Supplement.ClassicalFrom.order]) (retired ++ other ++ [
    `QIso.Supplement.ComponentInput.of_full, `QIso.Supplement.OrderInput.of_full])
  inspect `QIso.Supplement.OrderInput.of_full true reverse
    (retired ++ other ++ [`QIso.Supplement.OrderInput.full])
  let intrinsic := [`QIso.Supplement.Threshold.Test.bound, `QIso.Supplement.Threshold.height_bound,
    `QIso.Supplement.Threshold.action, `QIso.Supplement.Threshold.degree, `QIso.Overlap.leastIndex_action,
    `QIso.Supplement.Orders.scalar_powers, `QIso.Supplement.Orders.proportional,
    `QIso.Supplement.Orders.multiples, `QIso.Supplement.Threshold.binary]
  inspect `QIso.Supplement.Threshold.Test.bound true intrinsic.tail (retired ++ external)
  inspect `QIso.Supplement.Inputs.of_linear_order true [
    `QIso.Supplement.LinearOrderInput.aut, `QIso.Supplement.Threshold.Square.test,
    `QIso.Supplement.Threshold.square_of_order, `QIso.Supplement.Index.aut_two]
    (retired ++ [`QIso.Supplement.RepresentationInput, `QIso.Supplement.LinearOrderInput.full])
  let sectionData := polarSimple ++ linearSimple ++ [`QIso.Supplement.Sections.Occurs.le, `QIso.Supplement.Sections.degree,
    `QIso.Supplement.Sections.Occurs.restrict, `QIso.Supplement.Sections.Profile.height,
    `QIso.Supplement.Sections.Occurs.linear, `QIso.Supplement.Sections.Occurs.line,
    `QIso.Supplement.Sections.Occurs.polar, `QIso.Supplement.Sections.line_power,
    `QIso.Supplement.Sections.polar_power, `QIso.Supplement.Index.Linear.projective_lower,
    `QIso.Supplement.Index.line_lower, `QIso.Supplement.FullDegree.gain]
  inspect `QIso.Supplement.Sections.Profile.height true sectionData.tail (retired ++ external)
  inspect `QIso.Supplement.AutCover.residual true (sectionData ++ [
    `QIso.Supplement.Sections.Profile.test, `QIso.Supplement.AutCover, `QIso.Supplement.SimpleOrderInput])
    (retired ++ external.erase `QIso.Supplement.SimpleOrderInput)
  let weighted := [
    `QIso.Supplement.Amplification.Model, `QIso.Supplement.Amplification.Model.degree,
    `QIso.Supplement.Amplification.Growth.labels, `QIso.Supplement.Amplification.Weight.bound,
    `QIso.Supplement.Amplification.Weight.visible, `QIso.Supplement.Amplification.Reach.support,
    `QIso.Supplement.Unital.Pairing.extend, `QIso.Supplement.Unital.Pairing.visible,
    `QIso.Supplement.Unital.Pairing.charge, `QIso.Supplement.Unital.Pairing.pull_stabilizer,
    `QIso.Supplement.Unital.Pairing.orbit_bound_over, `QIso.Supplement.Unital.Pairing.index_bound_over,
    `QIso.Supplement.Unital.Pairing.isotropic_over, `QIso.Supplement.Index.character,
    `QIso.Supplement.Shears.visible_sum, `QIso.Supplement.Shears.fraction,
    `QIso.Supplement.Shears.detect, `QIso.Supplement.Shears.separate]
  inspect `QIso.Supplement.Amplification.Model.degree true weighted
    (retired ++ external ++ [`QIso.Supplement.Fusion.Line.degree])
  let amplified := [
    `QIso.Supplement.Amplification.field, `QIso.Supplement.Amplification.encode,
    `QIso.Supplement.Fusion.Directions.weight, `QIso.Supplement.Fusion.Directions.enough,
    `QIso.Supplement.Fusion.Directions.index, `QIso.Supplement.Fusion.Directions.pairing]
  let noFusion := retired ++ external ++ [
    `QIso.Supplement.Fusion.Line.degree, `QIso.Supplement.Fusion.Directions.Fused,
    `QIso.Supplement.Fusion.Directions.image, `QIso.Supplement.Index.aut_pair]
  inspect `QIso.Supplement.Shears.Direction.paired true (amplified ++ [
    `QIso.Supplement.Shears.Direction.amplified, `QIso.Supplement.Shears.Direction.growth,
    `QIso.Supplement.Shears.Direction.distinguish, `QIso.Supplement.Shears.Direction.reach]) noFusion
  let quadratic := amplified ++ [
    `QIso.Supplement.QuadraticLabels.Frame.nine, `QIso.Supplement.QuadraticLabels.Frame.model,
    `QIso.Supplement.QuadraticLabels.Frame.growth, `QIso.Supplement.QuadraticLabels.Frame.family,
    `QIso.Supplement.QuadraticLabels.Frame.pairs, `QIso.Supplement.QuadraticLabels.Frame.realize,
    `QIso.Supplement.QuadraticLabels.Frame.decode, `QIso.Supplement.QuadraticLabels.Frame.ready,
    `QIso.Supplement.QuadraticLabels.Frame.anchor, `QIso.Supplement.QuadraticLabels.Frame.read,
    `QIso.Supplement.QuadraticLabels.Frame.scaled, `QIso.Supplement.QuadraticLabels.squares,
    `QIso.Supplement.QuadraticLabels.cancel, `QIso.Supplement.Index.separates,
    `QIso.Supplement.Shears.labelling, `QIso.Supplement.Amplification.Reach.trans]
  inspect `QIso.Supplement.QuadraticLabels.Frame.degree true (quadratic ++ weighted) noFusion
  inspect `QIso.Supplement.QuadraticLabels.Frame.power true (quadratic ++ [
    `QIso.Supplement.Fusion.power_of_evidence, `QIso.Supplement.Fusion.power_of_labels]) noFusion
  inspect `QIso.Supplement.Fusion.Power.component true (weighted ++ [
    `QIso.Supplement.Fusion.Evidence.degree, `QIso.Supplement.Fusion.Line.degree,
    `QIso.Supplement.FiveDegree.from_power])
    (retired ++ external ++ [`QIso.Supplement.Fusion.Power.test])
  inspect `QIso.Supplement.Fusion.Power.transport true [
    `QIso.Supplement.Fusion.Evidence.transport, `QIso.Supplement.Fusion.Line.transport,
    `QIso.Supplement.Amplification.Model.transport, `QIso.Supplement.Amplification.Weight.map,
    `QIso.Supplement.Amplification.Growth.map]
    (retired ++ external)
  let ambient := quadratic ++ [
    `QIso.Supplement.CentralCoordinates.Block.Strings.frame, `QIso.Supplement.CentralCoordinates.Block.acts,
    `QIso.Supplement.CentralCoordinates.Block.point_add, `QIso.Supplement.CentralCoordinates.Block.generators_commute,
    `QIso.Supplement.CentralCoordinates.Block.twice, `QIso.Supplement.CentralCoordinates.Block.Preserves.closed,
    `QIso.Supplement.QuadraticLabels.ofSingle, `QIso.Supplement.QuadraticLabels.simultaneous,
    `QIso.Supplement.QuadraticLabels.collect, `QIso.Supplement.Amplification.Motion.compose]
  inspect `QIso.Supplement.CentralCoordinates.Block.Strings.degree true (ambient ++ weighted)
    noFusion
  inspect `QIso.Supplement.CentralCoordinates.Array.Moves.certificate true (ambient ++ [
    `QIso.Supplement.CentralCoordinates.Array.Moves.strings, `QIso.Supplement.CentralCoordinates.Array.Moves.readY,
    `QIso.Supplement.CentralCoordinates.Array.Moves.readOther, `QIso.Supplement.CentralCoordinates.Array.Moves.readX,
    `QIso.Supplement.CentralCoordinates.Array.Transfer.preserves, `QIso.Supplement.CentralCoordinates.Array.Twist.preserves,
    `QIso.Supplement.CentralCoordinates.Array.Twist.flip_preserves, `QIso.Supplement.CentralCoordinates.Array.block,
    `QIso.Supplement.CentralCoordinates.binary, `QIso.Supplement.CentralCoordinates.Block.Strings.certificate]) noFusion
  let fewAxes := [
    `QIso.Supplement.Panels.Frame.Permutes.four_solvable, `QIso.Supplement.Panels.Frame.Permutes.metabelian,
    `QIso.Supplement.RankOne.perm, `QIso.Supplement.Panels.Chambers.four_outer,
    `QIso.Supplement.Hexagon.Opposition.outer]
  inspect `QIso.Supplement.Panels.Covered.solvable true fewAxes noPanelShortcut
  let fourCount := [
    `QIso.Supplement.Panels.Chambers.four_labels, `QIso.Supplement.Panels.Frame.Permutes.four_bound,
    `QIso.Supplement.Panels.Frame.Permutes.by_factorial, `QIso.Supplement.Panels.Frame.Permutes.kernel_bound,
    `QIso.Supplement.Panels.label_product, `QIso.Supplement.Panels.Chambers.index]
  inspect `QIso.Supplement.Panels.Covered.square true (fourCount ++ [
    `QIso.Supplement.Panels.Chambers.four_square, `QIso.Supplement.Panels.Chambers.square_of_labels]) noPanelShortcut
  let costOfPairs := fourCount ++ [
    `QIso.Supplement.Panels.Chambers.Sizes.count, `QIso.Supplement.Panels.Chambers.Strong.cost,
    `QIso.Supplement.Panels.Chambers.Strong.second, `QIso.Supplement.Panels.Chambers.representative,
    `QIso.Supplement.Panels.Chambers.unique_opposite, `QIso.Supplement.Hexagon.Opposition.index]
  let noFewShortcut := noPanelShortcut ++ [
    `QIso.Supplement.Panels.Chambers.square, `QIso.Supplement.Panels.Chambers.four_square,
    `QIso.Supplement.Panels.Covered.square, `QIso.Supplement.Panels.Frame.Permutes.square_bound,
    `QIso.Supplement.Fusion.Power.pair]
  inspect `QIso.Supplement.Panels.Chambers.Sizes.count true costOfPairs noFewShortcut
  inspect `QIso.Supplement.Panels.Chambers.Sizes.outer true fewAxes noFewShortcut
  let dualParameters := costOfPairs ++ [
    `QIso.Supplement.PairedForms.Pairs.directions, `QIso.Supplement.PairedForms.Pairs.independent,
    `QIso.Supplement.PairedForms.Pairs.bracket, `QIso.Supplement.PairedForms.Transitive.injective,
    `QIso.Supplement.Fusion.power_of_evidence]
  let nondegenerate := dualParameters ++ [
    `QIso.Supplement.PairedForms.Pairs.line, `QIso.Supplement.PairedForms.Pairs.join,
    `QIso.Supplement.Fusion.Directions.bound, `QIso.Supplement.Fusion.Directions.index,
    `QIso.Supplement.Fusion.Directions.pairing, `QIso.Supplement.Fusion.power_of_field]
  inspect `QIso.Supplement.Panels.Chambers.Sizes.odd true (nondegenerate ++ [
    `QIso.Supplement.PairedForms.Pairs.seven, `QIso.Supplement.PairedForms.Pairs.scalar,
    `QIso.Supplement.PairedForms.Blocks.scalar]) noFewShortcut
  inspect `QIso.Supplement.Panels.Chambers.Sizes.twisted true (nondegenerate ++ [
    `QIso.Supplement.PairedForms.Pairs.ten, `QIso.Supplement.PairedForms.Pairs.quadratic,
    `QIso.Supplement.PairedForms.Pairs.trace, `QIso.Supplement.PairedForms.Blocks.doubled,
    `QIso.Supplement.PairedForms.Blocks.expand, `QIso.Supplement.PairedForms.Involution.quadratic,
    `QIso.Supplement.PairedForms.Involution.dual, `QIso.Supplement.PairedForms.Involution.nonzero,
    `QIso.Supplement.PairedForms.Involution.bilinear, `QIso.Supplement.PairedForms.Involution.opposite]) noFewShortcut
  inspect `QIso.Supplement.Panels.Chambers.Sizes.even true (dualParameters ++ ambient ++ [
    `QIso.Supplement.PairedForms.Binary.scaling, `QIso.Supplement.PairedForms.Binary.model,
    `QIso.Supplement.CentralCoordinates.Array.Moves.certificate, `QIso.Supplement.Fusion.power_of_labels])
    (noFewShortcut ++ [`QIso.Supplement.Fusion.Directions.bound, `QIso.Supplement.PairedForms.Blocks.scalar])
  let deletePair := [
    `QIso.Supplement.RootSystem.Chart.descent, `QIso.Supplement.RootSystem.Chart.shorten,
    `QIso.Supplement.RootSystem.Chart.cancel, `QIso.Supplement.RootSystem.Chart.pull,
    `QIso.Supplement.RootSystem.Chart.across,
    `QIso.Supplement.SimplyLaced.Pin.transported_between,
    `QIso.Supplement.RootSystem.negative_fixed]
  let coverRoots := deletePair ++ [
    `QIso.Supplement.RootSystem.Chart.normalizer, `QIso.Supplement.RootSystem.Chart.neutral,
    `QIso.Supplement.RootSystem.Chart.certified, `QIso.Supplement.RootSystem.Chart.exclusive,
    `QIso.Supplement.RootSystem.Chart.cover, `QIso.Supplement.RootSystem.Chart.turn,
    `QIso.Supplement.RootSystem.Chart.multiply, `QIso.Supplement.RootSystem.Chart.cross,
    `QIso.Supplement.RootSystem.Chart.extend, `QIso.Supplement.RootSystem.Chart.fold,
    `QIso.Supplement.RootSystem.Chart.either_side, `QIso.Supplement.RootSystem.Chart.permutes,
    `QIso.Supplement.RootSystem.Chart.follows, `QIso.Supplement.RootSystem.Chart.simple,
    `QIso.Supplement.RootSystem.Chart.fixes, `QIso.Supplement.RootSystem.Chart.torus_normalizes,
    `QIso.Supplement.RootSystem.Chart.conjugate,
    `QIso.Supplement.SimplyLaced.LocalData.gauss,
    `QIso.Supplement.SimplyLaced.Weight.through]
  let pairedRoots := coverRoots ++ [
    `QIso.Supplement.RootSystem.Chart.chambers, `QIso.Supplement.RootSystem.Chart.sylow,
    `QIso.Supplement.RootSystem.Chart.prime_index, `QIso.Supplement.RootSystem.Chart.borel_card,
    `QIso.Supplement.RootSystem.Chart.disjoint, `QIso.Supplement.RootSystem.Chart.common_normal,
    `QIso.Supplement.RootSystem.Chart.invariant, `QIso.Supplement.RootSystem.Chart.exchange,
    `QIso.Supplement.RootSystem.Chart.reverse_pair, `QIso.Supplement.RootSystem.Chart.unique,
    `QIso.Supplement.RootSystem.Chart.separate, `QIso.Supplement.RootSystem.Chart.impossible,
    `QIso.Supplement.RootSystem.Chart.omit_simple, `QIso.Supplement.RootSystem.Chart.minus_normal,
    `QIso.Supplement.RootSystem.Chart.detect, `QIso.Supplement.RootSystem.Chart.representative,
    `QIso.Supplement.RootSystem.Chart.primary, `QIso.Supplement.RootSystem.Chart.count,
    `QIso.Supplement.RootSystem.Chart.size, `QIso.Supplement.RootSystem.Chart.reduce,
    `QIso.Supplement.RootSystem.Chart.tail, `QIso.Supplement.RootSystem.Chart.normal_tail,
    `QIso.Supplement.RootSystem.Chart.normalized,
    `QIso.Supplement.RootSystem.coprime, `QIso.Supplement.RootSystem.exact_one,
    `QIso.Supplement.RootSystem.trivial_multiplier, `QIso.Supplement.RootSystem.action_pow]
  let rootTotals := pairedRoots ++ costOfPairs ++ [
    `QIso.Supplement.RootSystem.Chart.automorphisms, `QIso.Supplement.RootSystem.Chart.sizes,
    `QIso.Supplement.RootSystem.Chart.strong, `QIso.Supplement.RootSystem.Chart.cost,
    `QIso.Supplement.RootSystem.Chart.bound, `QIso.Supplement.RootSystem.Chart.encode,
    `QIso.Supplement.RootSystem.Chart.order]
  let noRootShortcut := noFewShortcut ++ [`QIso.Supplement.SimplyLaced.LocalData.chambers,
    `QIso.Supplement.SimplyLaced.LocalData.normalizer,
    `QIso.Supplement.SimplyLaced.LocalData.count_cells,
    `QIso.Supplement.SimplyLaced.Model.power, `QIso.Supplement.MixedPair.Pinned.pair]
  inspect `QIso.Supplement.RootSystem.Chart.descent true deletePair noRootShortcut
  inspect `QIso.Supplement.RootSystem.Chart.normalizer true coverRoots noRootShortcut
  inspect `QIso.Supplement.RootSystem.Chart.outer true (pairedRoots ++ fewAxes) noRootShortcut
  inspect `QIso.Supplement.RootSystem.Chart.automorphisms true rootTotals noRootShortcut
  let twoLattice := [
    `QIso.Supplement.TwoLengths.Data.chart, `QIso.Supplement.TwoLengths.Data.action_n,
    `QIso.Supplement.TwoLengths.Data.action_cube, `QIso.Supplement.TwoLengths.Data.action_six,
    `QIso.Supplement.TwoLengths.Data.simple_reversal, `QIso.Supplement.TwoLengths.V.cube,
    `QIso.Supplement.TwoLengths.V.reverse, `QIso.Supplement.TwoLengths.V.formula,
    `QIso.Supplement.TwoLengths.V.lower, `QIso.Supplement.TwoLengths.V.pos.reflect,
    `QIso.Supplement.TwoLengths.V.principal, `QIso.Supplement.TwoLengths.V.delete,
    `QIso.Supplement.TwoLengths.V.zero, `QIso.Supplement.TwoLengths.V.doubled,
    `QIso.Supplement.TwoLengths.Positive.descent, `QIso.Supplement.TwoLengths.Positive.involution]
  let faces := twoLattice ++ [
    `QIso.Supplement.TwoLengths.Data.binary, `QIso.Supplement.TwoLengths.Data.rotation,
    `QIso.Supplement.TwoLengths.Data.edge, `QIso.Supplement.TwoLengths.Data.interact,
    `QIso.Supplement.TwoLengths.Data.far_commute, `QIso.Supplement.TwoLengths.Data.short_le,
    `QIso.Supplement.TwoLengths.Data.strip, `QIso.Supplement.TwoLengths.Data.moved_high,
    `QIso.Supplement.TwoLengths.Data.near_sum, `QIso.Supplement.TwoLengths.Data.action_far,
    `QIso.Supplement.TwoLengths.Data.action_near, `QIso.Supplement.TwoLengths.V.near,
    `QIso.Supplement.TwoLengths.V.far, `QIso.Supplement.TwoLengths.Positive.edge,
    `QIso.Supplement.TwoLengths.Positive.separate, `QIso.Supplement.TwoLengths.Data.disjoint,
    `QIso.Supplement.TwoLengths.automatic, `QIso.Supplement.TwoLengths.fills,
    `QIso.Supplement.TwoLengths.test,
    `QIso.Supplement.MixedPair.Axes.Rotation.binary, `QIso.Supplement.MixedPair.Binary.last,
    `QIso.Supplement.RootSystem.Chart.disjoint]
  let twoGen := faces ++ mixedRegular ++ [
    `QIso.Supplement.TwoLengths.Presented.pair, `QIso.Supplement.TwoLengths.Data.split_pair,
    `QIso.Supplement.TwoLengths.Data.twisted_pair, `QIso.Supplement.TwoLengths.units,
    `QIso.Supplement.TwoLengths.quadratic_size]
  let noTwoShortcut := noRootShortcut ++ [`QIso.Supplement.SimplyLaced.Pinned.pair,
    `QIso.Supplement.Hexagon.Pinned.pair]
  inspect `QIso.Supplement.TwoLengths.Data.binary true faces (noTwoShortcut ++ mixedRegular)
  inspect `QIso.Supplement.TwoLengths.Presented.pair true twoGen noTwoShortcut
  inspect `QIso.Supplement.TwoLengths.Presented.outer true (pairedRoots ++ twoLattice ++
    fewAxes ++ [`QIso.Supplement.TwoLengths.Presented.covered]) noTwoShortcut
  let twoOrders := twoLattice ++ (rootTotals.erase `QIso.Supplement.RootSystem.Chart.automorphisms) ++ [
    `QIso.Supplement.TwoLengths.Data.sizes, `QIso.Supplement.TwoLengths.Data.size,
    `QIso.Supplement.TwoLengths.Data.product, `QIso.Supplement.TwoLengths.Data.reverses,
    `QIso.Supplement.TwoLengths.multipliers, `QIso.Supplement.TwoLengths.simple_product,
    `QIso.Supplement.TwoLengths.Long.bound, `QIso.Supplement.TwoLengths.Long.injective,
    `QIso.Supplement.TwoLengths.Long.inj, `QIso.Supplement.TwoLengths.Short.bound,
    `QIso.Supplement.TwoLengths.Short.inj, `QIso.Supplement.TwoLengths.V.axes_inj,
    `QIso.Supplement.TwoLengths.V.short.dual, `QIso.Supplement.TwoLengths.V.dual_inj,
    `QIso.Supplement.TwoLengths.V.dual_length, `QIso.Supplement.TwoLengths.V.long.shell,
    `QIso.Supplement.TwoLengths.TwoSquares.size, `QIso.Supplement.TwoLengths.TwoSquares.recover,
    `QIso.Supplement.TwoLengths.TwoSquares.two, `QIso.Supplement.TwoLengths.TwoSquares.component]
  inspect `QIso.Supplement.TwoLengths.Data.odd true (twoOrders ++ nondegenerate ++ [
    `QIso.Supplement.TwoLengths.Data.split_sizes, `QIso.Supplement.Panels.Chambers.Sizes.odd])
    noTwoShortcut
  inspect `QIso.Supplement.TwoLengths.Data.even true (twoOrders ++ dualParameters ++ ambient ++ [
    `QIso.Supplement.TwoLengths.Data.split_sizes, `QIso.Supplement.Panels.Chambers.Sizes.even])
    noTwoShortcut
  inspect `QIso.Supplement.TwoLengths.Data.twisted true (twoOrders ++ nondegenerate ++ [
    `QIso.Supplement.TwoLengths.Data.twisted_sizes, `QIso.Supplement.Panels.Chambers.Sizes.twisted,
    `QIso.Supplement.TwoLengths.quadratic_size]) noTwoShortcut
  let halfspaces := [
    `QIso.Supplement.RootSystem.Chart.partition, `QIso.Supplement.RootSystem.Chart.discard,
    `QIso.Supplement.RootSystem.Chart.erase, `QIso.Supplement.RootSystem.Chart.common,
    `QIso.Supplement.RootSystem.Chart.constrain, `QIso.Supplement.RootSystem.Chart.retains,
    `QIso.Supplement.RootSystem.Chart.product,
    `QIso.Supplement.TwoLengths.Data.orient, `QIso.Supplement.TwoLengths.V.progress,
    `QIso.Supplement.TwoLengths.V.weak, `QIso.Supplement.TwoLengths.Data.constrain,
    `QIso.Supplement.TwoLengths.Data.bracket]
  let polarLine := halfspaces ++ [
    `QIso.Supplement.TwoLengths.V.orthogonal, `QIso.Supplement.TwoLengths.V.total,
    `QIso.Supplement.TwoLengths.V.determine, `QIso.Supplement.TwoLengths.V.estimate,
    `QIso.Supplement.TwoLengths.V.Layer.strict, `QIso.Supplement.TwoLengths.Data.central,
    `QIso.Supplement.TwoLengths.Data.off, `QIso.Supplement.TwoLengths.Data.central_range,
    `QIso.Supplement.TwoLengths.Data.wing, `QIso.Supplement.TwoLengths.Data.seed,
    `QIso.Supplement.TwoLengths.upper_value, `QIso.Supplement.TwoLengths.StringPair.value,
    `QIso.Supplement.TwoLengths.StringPair.add, `QIso.Supplement.TwoLengths.StringPair.full,
    `QIso.Supplement.TwoLengths.StringPair.scale, `QIso.Supplement.TwoLengths.StringPair.product,
    `QIso.Supplement.TwoLengths.StringPair.transitive, `QIso.Supplement.TwoLengths.Data.transport,
    `QIso.Supplement.TwoLengths.Data.silent, `QIso.Supplement.TwoLengths.LongPair.action,
    `QIso.Supplement.TwoLengths.LongPair.match_index, `QIso.Supplement.TwoLengths.Data.family]
  let longPairs := polarLine ++ [
    `QIso.Supplement.TwoLengths.Data.five,
    `QIso.Supplement.PairedForms.Pairs.line, `QIso.Supplement.Fusion.Directions.bound,
    `QIso.Supplement.Fusion.Directions.index, `QIso.Supplement.Fusion.Directions.pairing]
  let noBlocks := noTwoShortcut ++ [
    `QIso.Supplement.TwoLengths.Data.even, `QIso.Supplement.TwoLengths.Data.odd,
    `QIso.Supplement.TwoLengths.Data.twisted, `QIso.Supplement.TwoLengths.Presented.pair,
    `QIso.Supplement.PairedForms.Pairs.join, `QIso.Supplement.Index.aut_pair]
  inspect `QIso.Supplement.TwoLengths.Data.five true longPairs noBlocks
  let longCosts := longPairs ++ twoOrders
  inspect `QIso.Supplement.TwoLengths.Data.split_large true (longCosts ++ [
    `QIso.Supplement.TwoLengths.Data.split_bound, `QIso.Supplement.Fusion.power_of_field]) noBlocks
  inspect `QIso.Supplement.TwoLengths.Data.twisted_large true (longCosts ++ [
    `QIso.Supplement.TwoLengths.Data.twisted_bound, `QIso.Supplement.Fusion.power_of_field]) noBlocks
  let rankFourTest := longCosts ++ [
    `QIso.Supplement.TwoLengths.Data.split_bound, `QIso.Supplement.TwoLengths.Data.twisted_bound,
    `QIso.Supplement.TwoLengths.Presented.index_bound, `QIso.Supplement.TwoLengths.Presented.test,
    `QIso.Supplement.Fusion.Line.minimum, `QIso.Supplement.Index.least]
  inspect `QIso.Supplement.TwoLengths.Presented.test true rankFourTest
    (noBlocks ++ [`QIso.Supplement.Fusion.Power.test])
  inspect `QIso.Supplement.TwoLengths.Presented true [
    `QIso.Supplement.TwoLengths.Data, `QIso.Supplement.TwoLengths.Split,
    `QIso.Supplement.MixedPair.Axes.Twisted, `QIso.Supplement.MixedPair.Axes.Cartan]
    (retired ++ external ++ [`QIso.Supplement.TwoLengths.DoubleString,
      `QIso.Supplement.TwoLengths.Data.Family, `QIso.Supplement.PairedForms.Blocks,
      `QIso.Supplement.CentralCoordinates.Array.Moves, `QIso.Supplement.Threshold.Test,
      `QIso.Supplement.Fusion.Power, `QIso.Supplement.Panels.Covered])
  inspect `QIso.Supplement.ExplicitModel true [
    `QIso.Supplement.TwoLengths.Presented, `QIso.Supplement.SimplyLaced.Model,
    `QIso.Supplement.Hexagon.RootModel, `QIso.Supplement.Ree.Image,
    `QIso.Supplement.Suzuki.Image, `QIso.Supplement.ClassicalFrom] (retired ++ external)
  let twoStrings := twoOrders ++ polarLine ++ [
    `QIso.Supplement.TwoLengths.V.axis_top, `QIso.Supplement.TwoLengths.Data.short_terms,
    `QIso.Supplement.TwoLengths.Data.double, `QIso.Supplement.TwoLengths.Data.direction_pos,
    `QIso.Supplement.TwoLengths.Data.direction_up, `QIso.Supplement.TwoLengths.Data.direction_side,
    `QIso.Supplement.TwoLengths.Data.scalar_action, `QIso.Supplement.TwoLengths.Data.partial_silent,
    `QIso.Supplement.TwoLengths.endWeight, `QIso.Supplement.TwoLengths.DoubleString.downward,
    `QIso.Supplement.TwoLengths.DoubleString.remainder, `QIso.Supplement.TwoLengths.DoubleString.components,
    `QIso.Supplement.TwoLengths.DoubleString.expand, `QIso.Supplement.TwoLengths.DoubleString.separate,
    `QIso.Supplement.TwoLengths.Data.Family.turn, `QIso.Supplement.TwoLengths.Data.Family.part_mem,
    `QIso.Supplement.TwoLengths.Data.Family.cross, `QIso.Supplement.TwoLengths.Data.Family.blocks,
    `QIso.Supplement.TwoLengths.Data.Family.apart_long, `QIso.Supplement.TwoLengths.ShortPair.match_index,
    `QIso.Supplement.TwoLengths.V.unlike]
  let polarSteps := twoStrings ++ nondegenerate ++ [
    `QIso.Supplement.TwoLengths.Data.Family.diagonal]
  let splitPolar := polarSteps ++ [
    `QIso.Supplement.TwoLengths.Data.odd_power, `QIso.Supplement.TwoLengths.Data.odd,
    `QIso.Supplement.TwoLengths.Coefficient.split, `QIso.Supplement.TwoLengths.Split.all,
    `QIso.Supplement.PairedForms.Pairs.scalar, `QIso.Supplement.PairedForms.Pairs.seven]
  let quadraticSteps := polarSteps ++ [
    `QIso.Supplement.TwoLengths.Data.twisted_power, `QIso.Supplement.TwoLengths.Data.twisted,
    `QIso.Supplement.TwoLengths.Quadratic.formula, `QIso.Supplement.TwoLengths.Quadratic.polar,
    `QIso.Supplement.TwoLengths.Coefficient.twisted,
    `QIso.Supplement.PairedForms.Pairs.quadratic, `QIso.Supplement.PairedForms.Involution.quadratic,
    `QIso.Supplement.PairedForms.Pairs.ten]
  let noRankShortcut := noTwoShortcut ++ [
    `QIso.Supplement.TwoLengths.Presented.pair, `QIso.Supplement.TwoLengths.Data.split_large,
    `QIso.Supplement.TwoLengths.Data.twisted_large, `QIso.Supplement.TwoLengths.Presented.test]
  inspect `QIso.Supplement.TwoLengths.Data.odd_power true splitPolar noRankShortcut
  inspect `QIso.Supplement.TwoLengths.Data.twisted_power true quadraticSteps noRankShortcut
  let binaryMotion := [
    `QIso.Supplement.TwoLengths.Data.Family.moves, `QIso.Supplement.TwoLengths.Data.Family.preserves,
    `QIso.Supplement.TwoLengths.Data.Family.interchange, `QIso.Supplement.TwoLengths.Data.Family.covers,
    `QIso.Supplement.TwoLengths.Data.Family.companion_commute, `QIso.Supplement.TwoLengths.Data.Family.companion_add,
    `QIso.Supplement.TwoLengths.Data.Family.product_reverse, `QIso.Supplement.TwoLengths.Data.Family.scaled,
    `QIso.Supplement.TwoLengths.Data.Family.shear, `QIso.Supplement.TwoLengths.Data.Family.last_swap,
    `QIso.Supplement.TwoLengths.Data.Family.last_twist, `QIso.Supplement.TwoLengths.Data.Family.linear_y,
    `QIso.Supplement.TwoLengths.Data.Family.linear_x, `QIso.Supplement.TwoLengths.Data.Family.transfer,
    `QIso.Supplement.TwoLengths.Data.Family.target, `QIso.Supplement.TwoLengths.Data.Family.ordered,
    `QIso.Supplement.TwoLengths.Data.Family.swapC, `QIso.Supplement.TwoLengths.Data.Family.swapD,
    `QIso.Supplement.TwoLengths.Data.Family.high_C, `QIso.Supplement.TwoLengths.Data.Family.high_B,
    `QIso.Supplement.TwoLengths.Data.Family.upper_character, `QIso.Supplement.TwoLengths.through_turn,
    `QIso.Supplement.TwoLengths.entry_weight, `QIso.Supplement.TwoLengths.low_weight,
    `QIso.Supplement.TwoLengths.square_unit, `QIso.Supplement.TwoLengths.middle_value,
    `QIso.Supplement.TwoLengths.Data.cut, `QIso.Supplement.TwoLengths.Data.short_cut,
    `QIso.Supplement.TwoLengths.Data.negative_terms, `QIso.Supplement.TwoLengths.Data.short_end,
    `QIso.Supplement.TwoLengths.Data.single, `QIso.Supplement.TwoLengths.V.over_short,
    `QIso.Supplement.TwoLengths.V.over_long, `QIso.Supplement.TwoLengths.Data.orthogonal,
    `QIso.Supplement.TwoLengths.Data.transport_zero, `QIso.Supplement.TwoLengths.Data.at_rest,
    `QIso.Supplement.TwoLengths.Data.stationary,
    `QIso.Supplement.CentralCoordinates.Array.Carries.transfer, `QIso.Supplement.CentralCoordinates.Array.Carries.twist,
    `QIso.Supplement.CentralCoordinates.Array.Exchanges.reverse]
  inspect `QIso.Supplement.TwoLengths.Data.Family.moves true binaryMotion noRankShortcut
  let splitEven := twoStrings ++ binaryMotion ++ dualParameters ++ ambient ++ [
    `QIso.Supplement.TwoLengths.Data.even_power, `QIso.Supplement.TwoLengths.Data.even,
    `QIso.Supplement.TwoLengths.Data.Family.long_x, `QIso.Supplement.TwoLengths.Data.Family.long_y,
    `QIso.Supplement.TwoLengths.Data.Family.coordinates_commute,
    `QIso.Supplement.CentralCoordinates.Array.Moves.certificate, `QIso.Supplement.Fusion.power_of_labels]
  inspect `QIso.Supplement.TwoLengths.Data.even_power true splitEven (noRankShortcut ++ [
    `QIso.Supplement.TwoLengths.Data.odd_power, `QIso.Supplement.TwoLengths.Data.twisted_power])
  let rankFourPower := splitPolar ++ quadraticSteps ++ splitEven ++ [
    `QIso.Supplement.TwoLengths.Data.split_power, `QIso.Supplement.TwoLengths.Presented.power]
  inspect `QIso.Supplement.TwoLengths.Presented.power true rankFourPower noRankShortcut
  inspect `QIso.Supplement.OrderInput.components true (rankFourPower ++ weighted ++ [
    `QIso.Supplement.Fusion.Power.component]) (retired ++ [`QIso.Supplement.PairInput])
  inspect `QIso.Supplement.Threshold.choice true rankFourTest
    (retired ++ [`QIso.Supplement.TwoLengths.Presented.power])
  inspect `QIso.Supplement.PairInput.full true twoGen (retired ++ [
    `QIso.Supplement.TwoLengths.Presented.power, `QIso.Supplement.TwoLengths.Presented.test])
  inspect `QIso.Supplement.SchreierInput.full true [`QIso.Supplement.TwoLengths.Presented.outer]
    (retired ++ [`QIso.Supplement.TwoLengths.Presented.power])
  let eightPair := [
    `QIso.Supplement.Octagon.Pinned.pair, `QIso.Supplement.Octagon.Link.generators,
    `QIso.Supplement.Octagon.Link.recover_roots, `QIso.Supplement.Octagon.Link.extract,
    `QIso.Supplement.Octagon.Link.both_sides]
  let eightOpp := [
    `QIso.Supplement.Octagon.Link.Intervals.align, `QIso.Supplement.Octagon.Link.Intervals.sylow,
    `QIso.Supplement.Octagon.Link.Intervals.normalizer, `QIso.Supplement.Octagon.Link.Intervals.disjoint,
    `QIso.Supplement.Octagon.Link.Intervals.primary, `QIso.Supplement.Octagon.Link.Intervals.cover,
    `QIso.Supplement.Octagon.Link.Intervals.disjoint_end, `QIso.Supplement.Octagon.Link.Intervals.positive_end,
    `QIso.Supplement.Octagon.Link.Intervals.recover, `QIso.Supplement.Octagon.Link.Intervals.invariant,
    `QIso.Supplement.Octagon.Link.Intervals.faithful]
  let eightOut := eightOpp ++ [
    `QIso.Supplement.Octagon.Covered.outer, `QIso.Supplement.Octagon.Link.Intervals.solvable,
    `QIso.Supplement.Octagon.Link.Intervals.metabelian]
  let eightPrice := eightOpp ++ [
    `QIso.Supplement.Octagon.Link.Intervals.automorphisms, `QIso.Supplement.Octagon.Link.Intervals.both_count,
    `QIso.Supplement.Octagon.Link.Intervals.linear_count, `QIso.Supplement.Octagon.Link.Intervals.torus_index,
    `QIso.Supplement.Octagon.Link.Intervals.cardinal]
  let eightTest := eightPrice ++ [
    `QIso.Supplement.Octagon.Covered.test, `QIso.Supplement.Suzuki.degree]
  let eightDegree := [
    `QIso.Supplement.Octagon.Link.Intervals.two_rows, `QIso.Supplement.Octagon.Link.Intervals.quiet_rows,
    `QIso.Supplement.Octagon.Link.Intervals.active_rows, `QIso.Supplement.Octagon.Link.Intervals.forces,
    `QIso.Supplement.Octagon.Link.Intervals.detects, `QIso.Supplement.Octagon.Link.Intervals.long_pair,
    `QIso.Supplement.Octagon.Link.Intervals.first_pair, `QIso.Supplement.Octagon.Link.Intervals.final_two,
    `QIso.Supplement.Octagon.Link.Intervals.upper_comm, `QIso.Supplement.Octagon.Link.Intervals.far_comm,
    `QIso.Supplement.Octagon.Link.Intervals.wing_pair, `QIso.Supplement.Octagon.Link.Intervals.alternate,
    `QIso.Supplement.Octagon.Link.Intervals.remove_second, `QIso.Supplement.Octagon.Link.Intervals.remove_first,
    `QIso.Supplement.Octagon.Link.Intervals.discard, `QIso.Supplement.Octagon.Link.Intervals.doubled,
    `QIso.Supplement.Octagon.Link.Intervals.apart, `QIso.Supplement.Octagon.Link.Intervals.inside,
    `QIso.Supplement.Octagon.Link.Intervals.near,
    `QIso.Supplement.Octagon.Rows.double, `QIso.Supplement.Octagon.Link.long_weights,
    `QIso.Supplement.Octagon.Link.short_weights, `QIso.Supplement.Octagon.Link.Arc.fixed,
    `QIso.Supplement.Octagon.Link.characters, `QIso.Supplement.Octagon.Weights.atA,
    `QIso.Supplement.Octagon.Weights.atB, `QIso.Supplement.Octagon.eliminate,
    `QIso.Supplement.Octagon.erase_map, `QIso.Supplement.Suzuki.wt_not_add,
    `QIso.Supplement.IndependentShears.Family.certificate, `QIso.Supplement.IndependentShears.Family.growth]
  let eightPower := eightPrice ++ eightDegree ++ [
    `QIso.Supplement.Octagon.Covered.power, `QIso.Supplement.Octagon.Link.Intervals.power,
    `QIso.Supplement.Fusion.power_of_labels]
  let noEightShortcut := legacy ++ external ++ [
    `QIso.Supplement.ExplicitModel, `QIso.Supplement.TwoLengths.Presented,
    `QIso.Supplement.SimplyLaced.Model, `QIso.Supplement.Hexagon.RootModel]
  inspect `QIso.Supplement.Octagon.Covered true [
    `QIso.Supplement.Octagon.Link.Intervals, `QIso.Supplement.Octagon.Link.Arc,
    `QIso.Supplement.Octagon.Link.Ends, `QIso.Supplement.Octagon.Wing,
    `QIso.Supplement.Octagon.Link]
    (noEightShortcut ++ [`QIso.Supplement.Fusion.Power, `QIso.Supplement.Threshold.Test,
      `QIso.Supplement.IndependentShears.Family, `QIso.Supplement.Amplification.Model])
  inspect `QIso.Supplement.Octagon.Pinned.pair true eightPair (noEightShortcut ++ [
    `QIso.Supplement.Octagon.Link.Intervals, `QIso.Supplement.Octagon.Link.Arc])
  inspect `QIso.Supplement.Octagon.Covered.outer true eightOut
    (noEightShortcut ++ [`QIso.Supplement.Octagon.Link.Intervals.two_rows])
  inspect `QIso.Supplement.Octagon.Covered.test true eightTest
    (noEightShortcut ++ [`QIso.Supplement.Octagon.Link.Intervals.two_rows])
  inspect `QIso.Supplement.Octagon.Covered.power true eightPower
    (noEightShortcut ++ [`QIso.Supplement.Octagon.Covered.test])
  inspect `QIso.Supplement.PairInput.full true eightPair retired
  inspect `QIso.Supplement.SchreierInput.full true eightOut retired
  inspect `QIso.Supplement.OrderInput.components true eightPower retired
  inspect `QIso.Supplement.Threshold.choice true eightTest retired
  WittPaths.check inspect legacy external retired
  let supportSize := [
    `QIso.Supplement.Fusion.Counts.sum, `QIso.Supplement.Fusion.Counts.subgroup,
    `QIso.Supplement.Fusion.Counts.mass, `QIso.Supplement.Fusion.comparison,
    `QIso.Supplement.Fusion.cancel, `QIso.Supplement.Fusion.counts,
    `QIso.Supplement.Unital.Pairing.two, `QIso.Supplement.Unital.Pairing.transport,
    `QIso.Supplement.Unital.Pairing.moved, `QIso.Supplement.Unital.Pairing.orbit_bound,
    `QIso.Supplement.Unital.Pairing.index_bound_over, `QIso.Supplement.Unital.Pairing.isotropic_over,
    `QIso.Supplement.Unital.Pairing.radical, `QIso.Supplement.Unital.Pairing.degree,
    `QIso.Supplement.Index.find, `QIso.Supplement.Index.character_count]
  inspect `QIso.Supplement.Unital.RootGroup.moving true supportSize (retired ++ external)
  let fusedLine := supportSize ++ [
    `QIso.Supplement.Fusion.Line, `QIso.Supplement.Fusion.Line.degree]
  inspect `QIso.Supplement.Fusion.Line.degree true fusedLine
    (retired ++ external ++ [`QIso.Supplement.Unital.RootGroup.dilations])
  let directions := [
    `QIso.Supplement.Fusion.Directions.Fused, `QIso.Supplement.Fusion.Directions.pairing,
    `QIso.Supplement.Fusion.Directions.axis_card, `QIso.Supplement.Fusion.Directions.inside,
    `QIso.Supplement.Fusion.Directions.reads, `QIso.Supplement.Fusion.Directions.Reads.unique,
    `QIso.Supplement.Fusion.Directions.mul_right, `QIso.Supplement.Fusion.Directions.inv_right,
    `QIso.Supplement.Fusion.Directions.record, `QIso.Supplement.Fusion.Directions.index,
    `QIso.Supplement.Fusion.Directions.surjective, `QIso.Supplement.Fusion.Directions.complete,
    `QIso.Supplement.Fusion.Directions.Independent, `QIso.Supplement.Fusion.Directions.image,
    `QIso.Supplement.Fusion.Directions.bound, `QIso.Supplement.Fusion.power_of_field,
    `QIso.Supplement.Fusion.Directions.square, `QIso.Supplement.Fusion.Power.pair,
    `QIso.Supplement.Index.aut_pair]
  inspect `QIso.Supplement.Fusion.Directions.price true directions
    (retired ++ external ++ [`QIso.Supplement.Fusion.Line.degree, `QIso.Supplement.RemainingBases])
  inspect `QIso.Supplement.Panels.Covered.estimates true (panelCount ++ fusedLine ++
    (directions.erase `QIso.Supplement.Index.aut_pair).erase `QIso.Supplement.Fusion.Power.pair ++ [
      `QIso.Supplement.Fusion.Power.test, `QIso.Supplement.Fusion.Power.component,
      `QIso.Supplement.Panels.Covered.power]) noPanelShortcut
  let coupled := fusedLine ++ weighted ++ mixedPath ++ [
    `QIso.Supplement.Fusion.Power.component, `QIso.Supplement.Fusion.Power.test,
    `QIso.Supplement.Fusion.Line.minimum, `QIso.Supplement.Index.least,
    `QIso.Supplement.FiveDegree.from_power, `QIso.Supplement.RemainingBases,
    `QIso.Supplement.RemainingBases.order, `QIso.Supplement.RemainingBases.test,
    `QIso.Supplement.Bases.OnCosets, `QIso.Supplement.Bases.OnCosets.minimum,
    `QIso.Supplement.Bases.inner_action, `QIso.Supplement.Bases.HasBase.cost,
    `QIso.Supplement.PairInput.residual, `QIso.Supplement.Inputs.of_simple_order]
  inspect `QIso.Supplement.Inputs.of_fusion true coupled
    (retired ++ [`QIso.Supplement.BaseInput, `QIso.Supplement.Inputs.of_bases,
      `QIso.Supplement.Inputs.of_full, `QIso.Factors.PairGeneration, `QIso.Factors.PrimitiveSize,
      `QIso.Factors.Schreier, `QIso.Supplement.PairInput.full])
  inspect `QIso.Supplement.RemainingBases.order true (fusedLine ++ [
    `QIso.Supplement.Fusion.Power.component, `QIso.Supplement.Bases.HasBase.cost])
    (retired ++ other ++ [`QIso.Supplement.BaseInput, `QIso.Supplement.Fusion.Power.test])
  inspect `QIso.Supplement.Fusion.Power.test true (fusedLine ++ weighted ++ [
    `QIso.Supplement.Fusion.Line.minimum, `QIso.Supplement.Index.least])
    (retired ++ external ++ [`QIso.Supplement.Fusion.Power.component])
  let baseCosets := [
    `QIso.Supplement.BaseInput, `QIso.Supplement.BaseInput.cosets,
    `QIso.Supplement.Bases.HasBase, `QIso.Supplement.Bases.length,
    `QIso.Supplement.Bases.HasBase.order, `QIso.Supplement.Primitive.coset_faithful,
    `QIso.Supplement.Primitive.coset_primitive, `QIso.Supplement.Primitive.coset_degree]
  let baseOrder := baseCosets ++ [
    `QIso.Supplement.BaseInput.order, `QIso.Supplement.Bases.HasBase.cost,
    `QIso.Supplement.Bases.HasBase.log]
  let baseMin := baseCosets ++ [
    `QIso.Supplement.BaseInput.minimum, `QIso.Supplement.Bases.inner_action,
    `QIso.Supplement.Bases.minimal, `QIso.Supplement.Bases.length_le]
  let baseTest := baseMin ++ [
    `QIso.Supplement.BaseInput.test, `QIso.Supplement.Bases.square,
    `QIso.Supplement.Threshold.Square.of_bound, `QIso.Supplement.Index.aut_pair,
    `QIso.Supplement.PairInput]
  inspect `QIso.Supplement.BaseInput.order true baseOrder (retired ++ other)
  inspect `QIso.Supplement.BaseInput.minimum true baseMin (retired ++ other)
  inspect `QIso.Supplement.BaseInput.test true baseTest
    (retired ++ [`QIso.Supplement.PairInput.full, `QIso.Factors.PairGeneration,
      `QIso.Supplement.OrderInput, `QIso.Supplement.SchreierInput])
  inspect `QIso.Supplement.Inputs.of_bases true
    (baseOrder ++ baseTest ++ [`QIso.Supplement.Inputs.of_simple_order,
     `QIso.Supplement.SchreierInput, `QIso.Supplement.SimpleOrderInput.bound])
    (retired ++ [`QIso.Supplement.Inputs.of_sections, `QIso.Supplement.Inputs.of_full,
     `QIso.Factors.PairGeneration, `QIso.Factors.PrimitiveSize, `QIso.Factors.Schreier])
  inspect `QIso.Supplement.Inputs.of_sections true (sectionData ++ [`QIso.Supplement.SectionCover,
    `QIso.Supplement.SectionCover.order, `QIso.Supplement.Sections.Profile.square,
    `QIso.Supplement.Threshold.Square.of_bound, `QIso.Supplement.Index.aut_pair,
    `QIso.Supplement.Inputs.of_simple_order]) (retired ++ [`QIso.Factors.PairGeneration])
  inspect `QIso.Supplement.Inputs.of_simple_order true [
    `QIso.Supplement.SimpleOrderInput, `QIso.Supplement.SimpleOrderInput.bound]
    (retired ++ [`QIso.Supplement.RepresentationInput, `QIso.Supplement.LinearOrderInput])
  let binaryForm := [`QIso.Supplement.BinaryForm.change_of_form,
    `QIso.Supplement.BinaryForm.preserves, `QIso.Supplement.BinaryForm.commute_change,
    `QIso.Supplement.BinaryForm.abelian, `QIso.Supplement.BinaryForm.normalize,
    `QIso.Supplement.BinaryForm.orthogonal]
  let lowPolar := binaryForm ++ [`QIso.Supplement.LowPolar.low, `QIso.Supplement.LowPolar.minimum,
    `QIso.Supplement.LowPolar.outside_linear, `QIso.Supplement.SplitFour.orthogonal,
    `QIso.Supplement.SplitFour.soluble, `QIso.Supplement.SplitFour.count,
    `QIso.Supplement.SplitFour.pairs, `QIso.Supplement.SplitFour.bound,
    `QIso.Supplement.SplitFour.arrange, `QIso.Supplement.SplitFour.transitive,
    `QIso.Supplement.SplitFour.split_order, `QIso.Supplement.SplitFour.commute,
    `QIso.Supplement.SplitFour.flip_second, `QIso.Supplement.SplitFour.solvable,
    `QIso.Supplement.SplitFour.via_index, `QIso.Supplement.RankOne.two_space,
    `QIso.Supplement.RankOne.nonsolvable, `QIso.Supplement.PolarPair.FullAt.carry,
    `QIso.Supplement.FixedPair.endpoint, `QIso.Supplement.NormCircle.one_pair,
    `QIso.Supplement.LowPolar.linear_image, `QIso.Supplement.LowPolar.plane,
    `QIso.Supplement.LowPolar.bounded, `QIso.Supplement.LowPolar.small_fixed,
    `QIso.Supplement.LowPolar.derived, `QIso.Supplement.LowPolar.field_square,
    `QIso.Supplement.LowPolar.torus, `QIso.Supplement.LowPolar.distinct,
    `QIso.Supplement.SmallRank.joint_order, `QIso.Supplement.SmallRank.Balanced.dvd,
    `QIso.Supplement.SmallRank.nonsplit, `QIso.Supplement.SmallRank.quadratic,
    `QIso.Supplement.SmallRank.short, `QIso.Supplement.LowPolar.rank_one,
    `QIso.Supplement.LowPolar.two_chart, `QIso.Supplement.LowPolar.full_chart,
    `QIso.Supplement.LowPolar.twisted_null,
    `QIso.Supplement.SmallRank.small_test, `QIso.Supplement.SmallRank.forty_two,
    `QIso.Supplement.SmallRank.grow, `QIso.Supplement.SmallRank.Generated.bound,
    `QIso.Supplement.SmallRank.generates, `QIso.Supplement.SmallRank.reaches,
    `QIso.Supplement.SmallRank.three, `QIso.Supplement.NormCircle.small,
    `QIso.Supplement.FixedPair.four, `QIso.Supplement.SmallRank.translation,
    `QIso.Supplement.SmallRank.slide, `QIso.Supplement.SmallRank.long,
    `QIso.Supplement.SmallRank.positive, `QIso.Supplement.SmallRank.negative,
    `QIso.Supplement.SmallRank.anisotropic_ready, `QIso.Supplement.SmallRank.separate,
    `QIso.Supplement.RankOne.three, `QIso.Supplement.Conic.nonsplit,
    `QIso.Supplement.RankOne.plane, `QIso.Supplement.RankOne.linear_cover,
    `QIso.Supplement.RankOne.transport_upper, `QIso.Supplement.RankOne.transport_lower,
    `QIso.Supplement.RankOne.linear_size, `QIso.Supplement.RankOne.polar_size,
    `QIso.Supplement.RankOne.slopes, `QIso.Supplement.RankOne.kernel,
    `QIso.Supplement.RankOne.combine, `QIso.Supplement.RankOne.Flips.recover,
    `QIso.Supplement.RankOne.line, `QIso.Supplement.RankOne.independent,
    `QIso.Supplement.RankOne.det_one, `QIso.Supplement.RankOne.width_bound]
  inspect `QIso.Supplement.LowPolar.low true lowPolar.tail
    (retired ++ external ++ [`QIso.Supplement.PolarPair.derived_pair, `QIso.Supplement.Index.aut_two])
  inspect `QIso.Supplement.PolarIndex.medium true
    [`QIso.Supplement.PolarIndex.order, `QIso.Supplement.PolarIndex.margin] (retired ++ external)
  inspect `QIso.Supplement.SmallDegree.six_other true
    [`QIso.Supplement.SmallDegree.prime_order, `QIso.Supplement.SmallDegree.prime_fixed,
    `QIso.Supplement.SmallDegree.larger, `QIso.Supplement.SmallDegree.narrow_three,
    `QIso.Supplement.SmallDegree.six_top, `QIso.Supplement.SmallDegree.six_three,
    `QIso.Supplement.SmallDegree.plane_labels, `QIso.Supplement.SmallDegree.single_level,
    `QIso.Supplement.SmallDegree.parallelogram, `QIso.Supplement.SmallDegree.weighted,
    `QIso.Supplement.SmallDegree.large_labels, `QIso.Supplement.SmallDegree.prime_line,
    `QIso.Supplement.SmallDegree.recurrence, `QIso.Supplement.SmallDegree.slice_zero,
    `QIso.Supplement.SmallDegree.slice_nz, `QIso.Supplement.Recognition.chart_count,
    `QIso.Supplement.FullDegree.count_with_coset, `QIso.Supplement.SmallDegree.five_log] (retired ++ external)
  inspect `QIso.Supplement.FullDegree.six true
    [`QIso.Supplement.FullDegree.connected, `QIso.Supplement.FullDegree.add_residue,
     `QIso.Supplement.FullDegree.norm_diff, `QIso.Supplement.Simplicity.at_pivot,
     `QIso.Supplement.Index.Isometric.count_chart] (retired ++ external)
  inspect `QIso.Supplement.FullDegree.flat_odd true
    [`QIso.Supplement.FullDegree.coefficient, `QIso.Supplement.FullDegree.flat_shell] (retired ++ external)
  inspect `QIso.Supplement.FullDegree.nonbinary true
    [`QIso.Supplement.FullDegree.orbit, `QIso.Supplement.FullDegree.wide_shell,
     `QIso.Supplement.Index.Isometric.count_chart] (retired ++ external)
  let polarOrders := lowPolar ++ [`QIso.Supplement.Faces.index, `QIso.Supplement.PolarIndex.direct,
    `QIso.Supplement.Index.semi_bound, `QIso.Supplement.Index.from_five,
    `QIso.Supplement.PolarIndex.aut_margin, `QIso.Supplement.Index.polar_order,
    `QIso.Supplement.Index.least, `QIso.Supplement.PolarIndex.minimum,
    `QIso.Supplement.Index.Isometric.lower, `QIso.Supplement.PolarIndex.null,
    `QIso.Supplement.PolarIndex.chart, `QIso.Supplement.Index.Isometric.count,
    `QIso.Supplement.Index.similitudes]
  inspect `QIso.Supplement.ClassicalFrom.split true polarOrders (retired ++ external ++ [`QIso.Supplement.PolarPair.derived_pair])
  let current := naturalDescent ++ splitOrder ++ [`QIso.Supplement.SimplyLaced.Model.test,
    `QIso.Supplement.Hexagon.RootModel.covered,
    `QIso.Supplement.Hexagon.Covered.test] ++ suzukiBounds ++ reeBounds ++ [`QIso.Supplement.Suzuki.Image.test,
    `QIso.Supplement.Ree.Image.test] ++ descent ++ polarOrders ++ [`QIso.Supplement.ClassicalFrom.split] ++ intrinsic ++ tests ++ deleted ++ classicalCase ++ [
    `QIso.Supplement.AutOrderInput, `QIso.Supplement.Threshold.choice,
    `QIso.Supplement.Threshold.bounds, `QIso.Supplement.Threshold.repeated,
    `QIso.Supplement.Threshold.bound, `QIso.Supplement.Threshold.scalars,
    `QIso.Supplement.Threshold.ambient, `QIso.Supplement.Threshold.faithful,
    `QIso.Supplement.Threshold.large, `QIso.Separation.Extension.unique,
    `QIso.Supplement.Implementer.summand, `QIso.Clifford.Motion.copies,
    `QIso.Supplement.Matrix.Frame.fourth, `QIso.Supplement.Matrix.Frame.Projection.large_simple_at,
    `QIso.Supplement.Implementer.separate, `QIso.Supplement.Deletion.Model.cyclic,
    `QIso.Supplement.Implementer.transported_scalar, `QIso.Supplement.Implementer.same_values,
    `QIso.Supplement.Isometry.universal_support, `QIso.Supplement.Isometry.derived_count,
    `QIso.Supplement.Isometry.support_bound, `QIso.Supplement.Threshold.known_pair,
    `QIso.Supplement.Index.aut_pair, `QIso.Supplement.Threshold.large_of_aut,
    `QIso.Supplement.LargeClassical.pair,
    `QIso.Supplement.ClassicalFrom.pair, `QIso.Supplement.AltAction.pair, `QIso.Supplement.SLImage.pair,
    `QIso.Supplement.constituent_of, `QIso.Supplement.Deletion.alt_copy,
    `QIso.Supplement.LargeClassical.representation, `QIso.Supplement.Alternating.large_deleted,
    `QIso.Supplement.alternatives_of, `QIso.Supplement.ExtendedNatural.descend,
    `QIso.Supplement.LinearModel.large_linear, `QIso.Supplement.LinearModel.extended,
    `QIso.Supplement.Deletion.Section.model]
  let previous := [`QIso.Supplement.LinearOrderInput, `QIso.Supplement.LinearOrderInput.full,
    `QIso.Supplement.RepresentationInput,
    `QIso.Supplement.SimpleOrderInput, `QIso.Supplement.small_index,
    `QIso.Supplement.primitive_of_classification, `QIso.Supplement.primitive_of_index,
    `QIso.Supplement.Implementer.classified, `QIso.Supplement.constituent]
  let noPairs := retired ++ previous ++ external ++ [`QIso.Supplement.Index.aut_two,
    `QIso.Supplement.LargeSection.rough, `QIso.Supplement.PairInput.full,
    `QIso.Supplement.Threshold.Square.test]
  let allowed := noPairs.erase `QIso.Supplement.AutOrderInput
  let witness := [`QIso.Supplement.Threshold.copy_index, `QIso.Supplement.Implementer.classified_cost,
    `QIso.Supplement.Implementer.field_count, `QIso.Supplement.Implementer.field_support,
    `QIso.Supplement.Implementer.natural_count, `QIso.Supplement.Implementer.transported_count,
    `QIso.Supplement.Isometry.derived_sixteen, `QIso.Supplement.Deletion.cyclic_quotient,
    `QIso.Supplement.Deletion.CyclicVector.ext, `QIso.Supplement.Deletion.Model.linear_count,
    `QIso.Supplement.Matrix.Frame.Projection.centralizer_room]
  let weaker := [`QIso.Supplement.Matrix.Frame.force_section, `QIso.Supplement.Implementer.expense,
    `QIso.Supplement.Implementer.classified_of, `QIso.Supplement.JointWeight.OuterOrder,
    `QIso.Supplement.JointWeight.OuterMass, `QIso.Supplement.TableWeight.index_square,
    `QIso.Supplement.TableWeight.primitive_index, `QIso.Supplement.StandardSocles.MinimalBase]
  inspect `QIso.Supplement.Deletion.cyclic_quotient true [`QIso.Supplement.Deletion.CyclicVector,
    `QIso.Supplement.Deletion.odd_cycle, `QIso.Supplement.Deletion.differences_span,
    `QIso.Supplement.Deletion.cycle_span, `QIso.Supplement.Deletion.expansion]
    [`QIso.Supplement.Deletion.Model, `QIso.Supplement.Deletion.Section.model,
     `QIso.Supplement.Dense, `QIso.Supplement.Implementer.Additive]
  inspect `QIso.Supplement.primitive_with_index true (witness ++ current)
    (allowed ++ weaker ++ [`QIso.Supplement.primitive_of_automorphisms])
  inspect `QIso.Supplement.primitive_of_automorphisms true
    (`QIso.Supplement.primitive_with_index :: (witness ++ current)) (allowed ++ weaker)
  inspect `QIso.Supplement.primitive_of_test true (current ++ [
    `QIso.Supplement.primitive_of_automorphisms, `QIso.Supplement.SimpleOrderInput,
    `QIso.Supplement.SimpleOrderInput.bound])
    (allowed.filter (· != `QIso.Supplement.SimpleOrderInput))
  let reduced := naturalDescent ++ WittPaths.wittPair ++ WittPaths.wittOut ++ WittPaths.wittTest ++ WittPaths.wittCost ++ eightPair ++ eightOut ++ eightTest ++ eightPower ++ rankFourTest ++ rankFourPower ++ splitOrder ++ splitPair ++ splitOut ++ [
    `QIso.Supplement.SimplyLaced.Model.test, `QIso.Supplement.SimplyLaced.Model.component] ++ rootCost ++ panelOut ++ chamberOut ++ forkPair ++ twoGen ++ mixedPath ++ pinnedPair ++ suzukiPair ++ suzukiOut ++ reePair ++ reeOut ++ [`QIso.Supplement.Suzuki.Image.component,
    `QIso.Supplement.Ree.Image.component] ++ fourOrder ++ current ++ [`QIso.Supplement.primitive_of_automorphisms] ++
    linOut ++ shortCosts ++ sizes ++ primitive ++ pairs ++ linearPairs ++ classicalPairs ++
    fixedPairs ++ [`QIso.Supplement.small_generators, `QIso.Supplement.ClassicalFrom.generators] ++ altOut ++ classicalOut ++ [
    `QIso.Supplement.OrderInput.full, `QIso.Supplement.ClassicalFrom.order,
    `QIso.Supplement.SLImage.order, `QIso.Supplement.SLImage.solvable,
    `QIso.Supplement.ComponentInput.full,
    `QIso.Supplement.LinearImage.pair, `QIso.Supplement.SLImage.pair, `QIso.Supplement.SL.pair, `QIso.Supplement.pair_image,
    `QIso.Supplement.ClassicalFrom.pair, `QIso.Supplement.PairInput.full,
    `QIso.Supplement.SchreierInput.full, `QIso.Supplement.ClassicalFrom.solvable, `QIso.Supplement.Outer.transport,
    `QIso.Supplement.pair_transport, `QIso.Supplement.AltAction.pair,
    `QIso.Supplement.AltAction.solvable, `QIso.Supplement.Outer.classical_solvable]
  let oldInputs := previous ++ [`QIso.Supplement.Inputs.of_fusion, `QIso.Supplement.RemainingBases,
    `QIso.Supplement.Inputs.of_bases, `QIso.Supplement.BaseInput, `QIso.Supplement.Inputs.of_sections, `QIso.Supplement.Inputs.of_linear_order,
    `QIso.Supplement.Inputs.of_simple_order, `QIso.Supplement.Inputs.of_representation,
    `QIso.Supplement.RepresentationInput.bound, `QIso.Supplement.Inputs.of_full, `QIso.Supplement.ComponentInput.of_full,
    `QIso.Supplement.OrderInput.of_full, `QIso.Supplement.ComponentInput.restrict,
    `QIso.Supplement.PairInput.of_full,
    `QIso.Supplement.SchreierInput.of_full]
  inspect `QIso.Supplement.Inputs.laws true reduced (retired ++ oldInputs)
  let route := [`QIso.SourcePlan.plan, `QIso.Rebuilt.program, `QIso.FibreWindow.run]
  let colors := [`QIso.Supplement.Colors.rank, `QIso.Supplement.Colors.filterLeaf,
    `QIso.Supplement.Colors.access, `QIso.WideBoard.prepared]
  let outputs := [`QIso.Supplement.Colors.answer, `QIso.Supplement.Colors.total,
    `QIso.Sims.Cache.finish, `QIso.Records.join]
  let reader := [`QIso.Supplement.Trace.replay, `QIso.Supplement.Trace.terminal,
    `QIso.Supplement.Trace.token, `QIso.Supplement.Trace.sequence]
  let forbidden := [`QIso.Supplement.Trace.code, `QIso.Supplement.Trace.recordOf,
    `QIso.Supplement.Trace.latinCode, `QIso.Rebuilt.answer, `QIso.Supplement.Colors.answer,
    `QIso.Supplement.Colors.Tagged.answer]
  inspect `QIso.Supplement.Inputs.certified true (route ++ [
    `QIso.Supplement.Inputs.colored, `QIso.Supplement.Inputs.representations,
    `QIso.Supplement.primitive_of_automorphisms, `QIso.Supplement.Threshold.choice,
    `QIso.Supplement.projective_law, `QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms,
    `QIso.Supplement.Colors.ordinary_correct, `QIso.Supplement.Colors.latin_correct,
    `QIso.Supplement.Trace.replay_reads, `QIso.Supplement.Trace.all_close,
    `QIso.Supplement.Trace.length_formula, `QIso.Supplement.Trace.menu_iff]) []
  inspect `QIso.Supplement.Inputs.allOrders true (route ++ [
    `QIso.Supplement.Inputs.representations, `QIso.Supplement.AllOrders.Cut.correct,
    `QIso.Supplement.AllOrders.Direct.correct, `QIso.Supplement.AllOrders.Direct.rejection,
    `QIso.Supplement.AllOrders.Direct.sift_bound, `QIso.Supplement.Trace.all_close,
    `QIso.Supplement.Trace.length_formula, `QIso.Supplement.Trace.menu_iff,
    `QIso.Supplement.Cayley.transported, `QIso.Supplement.Cayley.uncolored,
    `QIso.Supplement.Colors.Tagged.aggregate_bound, `QIso.Supplement.Colors.total_bound]) []
  inspect `QIso.Supplement.Colors.ordinary false (route ++ colors ++ outputs) []
  inspect `QIso.Supplement.Colors.latin false (route ++ colors ++ outputs ++ [
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Supplement.Colors.Tagged.aggregate]) []
  inspect `QIso.Supplement.Trace.plain false (route ++ reader) forbidden
  inspect `QIso.Supplement.Trace.plainLatin false (route ++ reader) forbidden
  inspect `QIso.Supplement.Trace.ordinaryReader false (route ++ reader ++ colors) forbidden
  inspect `QIso.Supplement.Trace.taggedReader false (route ++ reader ++ colors) forbidden
  inspect `QIso.Supplement.Inputs.withVerificationCounts true [
    `QIso.Supplement.Inputs.allOrders, `QIso.Supplement.Verification.orderCut_eq,
    `QIso.Supplement.Verification.tracks_walk, `QIso.Supplement.Verification.tracks_scan,
    `QIso.Supplement.Verification.direct_count, `QIso.Supplement.Verification.ledger,
    `QIso.Supplement.Verification.plain_weighted, `QIso.Supplement.Verification.color_weighted,
    `QIso.Supplement.Verification.colored_latin_bound] []
  let active := [`QIso.SourcePlan.plan, `QIso.FibreWindow.run, `QIso.Rebuilt.instrument,
    `QIso.Supplement.AllOrders.Direct.attempt, `QIso.Supplement.Verification.Read.select,
    `QIso.Supplement.Verification.walk, `QIso.Supplement.Verification.scan,
    `QIso.Supplement.Verification.price]
  let hidden := forbidden ++ [`QIso.Supplement.AllOrders.Direct.data,
    `QIso.Supplement.AllOrders.Direct.answer, `QIso.Supplement.Verification.charge,
    `QIso.Stack.visits, `QIso.Rebuilt.search, `QIso.Rebuilt.receipts]
  inspect `QIso.Supplement.Verification.Read.table false active hidden
  inspect `QIso.Supplement.Verification.Read.square false active hidden
  inspect `QIso.Supplement.Verification.Read.coloredTable false (active ++ colors) hidden
  inspect `QIso.Supplement.Verification.Read.coloredSquare false (active ++ colors) hidden
  let arrays := [`QIso.Supplement.Grids.run, `QIso.Supplement.Grids.pair,
    `QIso.Supplement.Grids.validate, `QIso.Supplement.Grids.shape, `QIso.Supplement.Grids.line,
    `QIso.Supplement.Grids.mark, `QIso.Input.make, `QIso.Input.entry]
  inspect `QIso.Supplement.Grids.search false arrays [`QIso.Input.decode]
  inspect `QIso.Supplement.Grids.inspect false (arrays ++ [`QIso.Supplement.Verification.finish])
    (hidden ++ [`QIso.Input.decode, `QIso.Supplement.Grids.search])
  inspect `QIso.Supplement.Inputs.grids true (arrays ++ [
    `QIso.Supplement.Inputs.withVerificationCounts, `QIso.Supplement.Grids.mark_spec,
    `QIso.Supplement.Grids.validate_spec, `QIso.Supplement.Grids.agreement,
    `QIso.Supplement.Grids.inspect_bound, `QIso.Supplement.Grids.grids_le]) []
  inspect `QIso.Supplement.Inputs.range true (route ++ [
    `QIso.Supplement.Inputs.representations, `QIso.Supplement.Paper.range_iff,
    `QIso.Supplement.Paper.local_coefficient, `QIso.Supplement.Paper.shift,
    `QIso.Supplement.Paper.coefficient, `QIso.Rebuilt.eventually_checked,
    `QIso.Supplement.Colors.all, `QIso.Supplement.Trace.all]) []
  let compiled := [`QIso.Supplement.Ranking.Comparison.first,
    `QIso.Supplement.Ranking.Comparison.slot, `QIso.Supplement.Ranking.Comparison.build,
    `QIso.Supplement.Ranking.components, `QIso.Supplement.Ranking.fields,
    `QIso.Supplement.Grids.Test.scan, `QIso.Supplement.Colors.pack]
  let omitRanks := [`QIso.Supplement.Colors.rank, `QIso.Supplement.Ranking.join,
    `QIso.Supplement.Ranking.Comparison.classicalTest]
  inspect `QIso.Supplement.Ranking.join false compiled
    [`QIso.Supplement.Colors.rank, `QIso.Supplement.Ranking.Comparison.classicalTest]
  let labels := [`QIso.Supplement.Ranking.lookup, `QIso.Supplement.Ranking.work,
    `QIso.Supplement.Ranking.source, `QIso.Supplement.Ranking.target]
  inspect `QIso.Supplement.Ranking.start false (arrays ++ labels) omitRanks
  inspect `QIso.Supplement.Ranking.read false (arrays ++ labels)
    (hidden ++ omitRanks ++ [`QIso.Supplement.Ranking.start])
  let filtered := [`QIso.Supplement.Colors.filterLeaf, `QIso.Supplement.Colors.access,
    `QIso.WideBoard.prepared]
  inspect `QIso.Supplement.Ranking.solveTable false (route ++ filtered ++ outputs) omitRanks
  inspect `QIso.Supplement.Ranking.solveSquare false (route ++ filtered ++ outputs ++ [
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Supplement.Colors.Tagged.aggregate]) omitRanks
  inspect `QIso.Supplement.Ranking.readTable false (active ++ filtered) (hidden ++ omitRanks)
  inspect `QIso.Supplement.Ranking.readSquare false (active ++ filtered) (hidden ++ omitRanks)
  inspect `QIso.Supplement.Inputs.finiteColors true (reduced ++ projective ++ compiled ++ arrays ++
    labels ++ [
    `QIso.Supplement.primitive_of_automorphisms, `QIso.Supplement.Threshold.choice,
    `QIso.Supplement.projective_law, `QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms,
    `QIso.Supplement.Inputs.grids, `QIso.Supplement.Paper.bound_eq,
    `QIso.Supplement.Ranking.store, `QIso.Supplement.Ranking.serve,
    `QIso.Supplement.Ranking.join_bound, `QIso.Supplement.Ranking.polynomial,
    `QIso.Supplement.Ranking.Comparison.same_first]) (retired ++ oldInputs)
  IO.println "PATHS PASS quartic indices, dimension 10, actual requests, internal and outer digits, fourth power, weighted index, factor 12, joint index and constituent, cyclic quotient, soluble powers, quotient restriction, concrete classical socles, simple orders, representation reductions, search and verification"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let fields := getStructureFields env `QIso.Supplement.Inputs
  unless fields == #[`permutation, `pair, `schreier, `nonalternating] do
    throwError "Unexpected Inputs fields {fields}"
  IO.println "INPUTS PASS permutation pair schreier nonalternating"
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut all : Array Name := #[]
  let mut modules := 0
  let mut frozen := 0
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    unless (`Quasigroup).isPrefixOf n || (`Supplement).isPrefixOf n do continue
    if n == `Quasigroup || n == `Supplement then continue
    modules := modules + 1
    if (`Quasigroup).isPrefixOf n then frozen := frozen + 1
    else IO.println s!"SOURCE {n}"
    for c in env.header.moduleData[i]!.constants do
      if c.isAxiom || getOriginalConstKind? env c.name == some .axiom then
        throwError "Project axiom {c.name}"
      items := items.insert c.name c
      all := all.push c.name
  if frozen != 4754 || modules ≤ frozen then throwError "Incomplete inventory"
  paths items
  let task : CollectAxioms.M Unit := all.forM CollectAxioms.collect
  let (_, audit) := (task.run env).run {}
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless permitted.contains ax do throwError "Disallowed axiom {ax}"
  IO.println s!"AXIOMS PASS {modules} modules, {all.size} declarations including generated names"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"

#print axioms QIso.Supplement.LargeClassical.order
#print axioms QIso.Supplement.RankTwo.Image.component
#print axioms QIso.Supplement.OrderInput.full
#print axioms QIso.Supplement.OrderInput.of_full
#print axioms QIso.Supplement.order_iff_primitive
#print axioms QIso.Supplement.ComponentInput.full
#print axioms QIso.Supplement.ComponentInput.of_full
#print axioms QIso.Supplement.component_iff_primitive
#print axioms QIso.Supplement.SL.pair
#print axioms QIso.Supplement.ClassicalFrom.order
#print axioms QIso.Supplement.BinaryFour.alternating
#print axioms QIso.Supplement.Suzuki.generators
#print axioms QIso.Supplement.Suzuki.order
#print axioms QIso.Supplement.Suzuki.Image.outer
#print axioms QIso.Supplement.Suzuki.Image.simple
#print axioms QIso.Supplement.Suzuki.Image.estimate
#print axioms QIso.Supplement.Suzuki.Image.test
#print axioms QIso.Supplement.Suzuki.Image.component
#print axioms QIso.Supplement.Ree.generators
#print axioms QIso.Supplement.Ree.order
#print axioms QIso.Supplement.Ree.Image.outer
#print axioms QIso.Supplement.Ree.Image.simple
#print axioms QIso.Supplement.Ree.Image.estimate
#print axioms QIso.Supplement.Ree.Image.test
#print axioms QIso.Supplement.Ree.Image.component
#print axioms QIso.Supplement.Ree.short_eq
#print axioms QIso.Supplement.Suzuki.short_eq
#print axioms QIso.Supplement.ClassicalFrom.outer
#print axioms QIso.Supplement.ClassicalFrom.solvable
#print axioms QIso.Supplement.ClassicalFrom.split
#print axioms QIso.Supplement.primitive_of_test
#print axioms QIso.Supplement.primitive_of_automorphisms
#print axioms QIso.Supplement.Threshold.height_bound
#print axioms QIso.Supplement.Inputs.of_linear_order
#print axioms QIso.Supplement.Panels.Covered.estimates
#print axioms QIso.Supplement.Panels.Covered.solvable
#print axioms QIso.Supplement.Unital.Pairing.moved
#print axioms QIso.Supplement.Fusion.Directions.price
#print axioms QIso.Supplement.RootSystem.Chart.descent
#print axioms QIso.Supplement.RootSystem.Chart.normalizer
#print axioms QIso.Supplement.RootSystem.Chart.outer
#print axioms QIso.Supplement.RootSystem.Chart.automorphisms
#print axioms QIso.Supplement.TwoLengths.Presented.pair
#print axioms QIso.Supplement.TwoLengths.Presented.outer
#print axioms QIso.Supplement.TwoLengths.Data.binary
#print axioms QIso.Supplement.TwoLengths.Data.odd
#print axioms QIso.Supplement.TwoLengths.Data.even
#print axioms QIso.Supplement.TwoLengths.Data.twisted
#print axioms QIso.Supplement.TwoLengths.Presented.test
#print axioms QIso.Supplement.TwoLengths.Data.family
#print axioms QIso.Supplement.TwoLengths.Data.split_large
#print axioms QIso.Supplement.TwoLengths.Data.twisted_large
#print axioms QIso.Supplement.TwoLengths.Presented.power
#print axioms QIso.Supplement.TwoLengths.Data.Family.moves
#print axioms QIso.Supplement.TwoLengths.Data.even_power
#print axioms QIso.Supplement.TwoLengths.Data.twisted_power
#print axioms QIso.Supplement.TwoLengths.Data.odd_power
#print axioms QIso.Supplement.Octagon.Pinned.pair
#print axioms QIso.Supplement.Octagon.Covered.outer
#print axioms QIso.Supplement.Octagon.Covered.test
#print axioms QIso.Supplement.Octagon.Covered.power
#print axioms QIso.Supplement.Octagon.Link.Intervals.long_pair
#print axioms QIso.Supplement.Octagon.Link.Intervals.two_rows
#print axioms QIso.Supplement.IndependentShears.Family.certificate
#print axioms QIso.Supplement.Witt.Preserves.five
#print axioms QIso.Supplement.Witt.Preserves.four
#print axioms QIso.Supplement.Witt.Action.generating
#print axioms QIso.Supplement.Witt.Action.automorphisms
#print axioms QIso.Supplement.Witt.Action.component
#print axioms QIso.Supplement.Witt.Model.pair
#print axioms QIso.Supplement.Witt.Model.outer
#print axioms QIso.Supplement.Witt.Model.test
#print axioms QIso.Supplement.Witt.Model.component
#print axioms QIso.Supplement.Witt.Preserves.three
#print axioms QIso.Supplement.Witt.Plane.generate
#print axioms QIso.Supplement.Witt.Plane.recognized
#print axioms QIso.Supplement.Witt.Plane.out_dvd
#print axioms QIso.Supplement.Witt.Plane.automorphisms
#print axioms QIso.Supplement.Witt.Plane.component
#print axioms QIso.Supplement.Natural.rank_one_operators
#print axioms QIso.Supplement.RankOneOperators.line
#print axioms QIso.Supplement.RankOneOperators.contains
#print axioms QIso.Supplement.ScalarChart.same_scalars
#print axioms QIso.Supplement.homothetic_descent
#print axioms QIso.Supplement.Witt.PreservesLittle.eleven
#print axioms QIso.Supplement.Witt.PreservesLittle.twelve
#print axioms QIso.Supplement.Witt.Eleven.eight
#print axioms QIso.Supplement.Witt.Eleven.pair
#print axioms QIso.Supplement.Witt.Eleven.generate
#print axioms QIso.Supplement.Witt.Eleven.recognized
#print axioms QIso.Supplement.Witt.Eleven.aut_dvd
#print axioms QIso.Supplement.Witt.Twelve.pair
#print axioms QIso.Supplement.Witt.Twelve.two
#print axioms QIso.Supplement.Witt.Twelve.aut_dvd
#print axioms QIso.Supplement.Witt.Twelve.out_dvd
#print axioms QIso.Supplement.Witt.Twelve.component
#print axioms QIso.Supplement.ExactLift.additive_scalar
#print axioms QIso.Supplement.ExactLift.commutative
#print axioms QIso.Supplement.ExactLift.exact_of_projective
#print axioms QIso.Supplement.ExactLift.unique
#print axioms QIso.Supplement.ExactLift.natural
#print axioms QIso.Supplement.JointWeight.orbit_product
#print axioms QIso.Supplement.JointWeight.average
#print axioms QIso.Supplement.JointWeight.productBound
#print axioms QIso.Supplement.JointWeight.product
#print axioms QIso.Supplement.JointWeight.OuterOrder.square
#print axioms QIso.Supplement.JointWeight.OuterOrder.mass
#print axioms QIso.Supplement.JointWeight.facts
#print axioms QIso.Supplement.JointWeight.mass
#print axioms QIso.Supplement.JointWeight.paratopisms
#print axioms QIso.Supplement.JointWeight.carry
#print axioms QIso.Supplement.JointWeight.restriction
#print axioms QIso.Supplement.OrbitLabels.route
#print axioms QIso.Supplement.OrbitLabels.small
#print axioms QIso.Supplement.OrbitLabels.lookup
#print axioms QIso.Supplement.OrbitLabels.scans
#print axioms QIso.Supplement.SimpleOrders.matrix_iff
#print axioms QIso.Supplement.SimpleOrders.of_scalars
#print axioms QIso.Supplement.SimpleOrders.Seven.power
#print axioms QIso.Supplement.SimpleOrders.Seven.nonclassical
#print axioms QIso.Supplement.SimpleOrders.of_one_action
#print axioms QIso.Supplement.SimpleOrders.residual_of_previous
#print axioms QIso.Supplement.SimpleOrders.Nonclassical.residual
#print axioms QIso.Supplement.SimpleOrders.Residual.laws
#print axioms QIso.Supplement.SimpleOrders.Residual.table
#print axioms QIso.Supplement.SimpleOrders.Residual.restriction
#print axioms QIso.Supplement.SimpleOrders.carry
#print axioms QIso.Supplement.TableWeight.three_quarters
#print axioms QIso.Supplement.TableWeight.retained_axis
#print axioms QIso.Supplement.TableWeight.hidden
#print axioms QIso.Supplement.TableWeight.primitive_cost
#print axioms QIso.Supplement.TableWeight.outer_costs
#print axioms QIso.Supplement.TableWeight.linear_induction
#print axioms QIso.Supplement.TableWeight.transitive
#print axioms QIso.Supplement.TableWeight.product
#print axioms QIso.Supplement.TableWeight.letters
#print axioms QIso.Supplement.TableWeight.mass
#print axioms QIso.Supplement.TableWeight.of_three
#print axioms QIso.Supplement.TableWeight.bare_costs
#print axioms QIso.Supplement.Index.generator_log
#print axioms QIso.Supplement.Index.abelian_tensor
#print axioms QIso.Supplement.Index.log_large
#print axioms QIso.Supplement.Index.log_small
#print axioms QIso.Supplement.Index.total
#print axioms QIso.Supplement.Index.square_product
#print axioms QIso.Supplement.Matrix.Frame.Projection.abelian_field
#print axioms QIso.Supplement.Matrix.Frame.Projection.width_three
#print axioms QIso.Supplement.Matrix.Frame.Projection.piece_three
#print axioms QIso.Supplement.Restrict.sizes
#print axioms QIso.Supplement.Restrict.faithful
#print axioms QIso.Supplement.TableWeight.block_degree
#print axioms QIso.Supplement.TableWeight.simple_centralizer
#print axioms QIso.Supplement.TableWeight.orbit_degree
#print axioms QIso.Supplement.TableWeight.copy_degree
#print axioms QIso.Supplement.TableWeight.large_section_cost
#print axioms QIso.Supplement.TableWeight.fourth
#print axioms QIso.Supplement.TableWeight.tiny_space
#print axioms QIso.Supplement.TableWeight.linear_margin
#print axioms QIso.Supplement.TableWeight.full_cut
#print axioms QIso.Supplement.TableWeight.missing_cost
#print axioms QIso.Supplement.Matrix.Frame.fourth
#print axioms QIso.Supplement.Matrix.Frame.quarter
#print axioms QIso.Supplement.Matrix.Frame.twist_budget
#print axioms QIso.Supplement.TableWeight.elementary_price
#print axioms QIso.Supplement.TableWeight.large_section_cost
#print axioms QIso.Supplement.TableWeight.bound
#print axioms QIso.Supplement.TableWeight.autotopisms
#print axioms QIso.Supplement.TableWeight.latin
#print axioms QIso.Supplement.TableWeight.capped
#print axioms QIso.Supplement.TableWeight.carry
#print axioms QIso.Supplement.StandardSocles.restrict_image
#print axioms QIso.Supplement.StandardSocles.scalar_kernel
#print axioms QIso.Supplement.StandardSocles.derived_quotient
#print axioms QIso.Supplement.StandardSocles.Row.source
#print axioms QIso.Supplement.StandardSocles.least
#print axioms QIso.Supplement.StandardSocles.primitive
#print axioms QIso.Supplement.StandardSocles.Standard.classical
#print axioms QIso.Supplement.StandardSocles.Orders.residual
#print axioms QIso.Supplement.StandardSocles.MinimalBase.power
#print axioms QIso.Supplement.StandardSocles.MinimalBase.orders
#print axioms QIso.Supplement.TableWeight.elementary_section
#print axioms QIso.Supplement.TableWeight.soluble_permutation
#print axioms QIso.Supplement.TableWeight.soluble_four
#print axioms QIso.Supplement.MixedDimension.chief_price
#print axioms QIso.Supplement.MixedDimension.schedule
#print axioms QIso.Supplement.MixedDimension.execute
#print axioms QIso.Supplement.MixedDimension.complete
#print axioms QIso.Supplement.MixedDimension.agrees
#print axioms QIso.Supplement.MixedDimension.original_bound
#print axioms QIso.Supplement.Requests.measured
#print axioms QIso.Supplement.LayerRequests.digit
#print axioms QIso.Supplement.DigitRequests.requests
#print axioms QIso.Supplement.DigitRequests.at_order
#print axioms QIso.Supplement.ShearRequests.projection
#print axioms QIso.Supplement.ShearRequests.Split.total
#print axioms QIso.Supplement.ShearRequests.replay_bound
#print axioms QIso.Supplement.ShearRequests.precise
#print axioms QIso.Supplement.ShearRequests.at_order
#print axioms QIso.Supplement.TableWeight.soluble_five
#print axioms QIso.Supplement.TableWeight.affine_five
#print axioms QIso.Supplement.TableWeight.affine_six
#print axioms QIso.Supplement.TableWeight.primitive_index
#print axioms QIso.Supplement.Deletion.cyclic_quotient
#print axioms QIso.Supplement.Deletion.CyclicVector.ext
#print axioms QIso.Supplement.Deletion.Model.linear_count
#print axioms QIso.Supplement.SectionAt.square
#print axioms QIso.Supplement.Matrix.Frame.Projection.centralizer_room
#print axioms QIso.Supplement.Matrix.Frame.Projection.large_simple_at
#print axioms QIso.Supplement.Implementer.field_count
#print axioms QIso.Supplement.Implementer.field_support
#print axioms QIso.Supplement.Isometry.derived_sixteen
#print axioms QIso.Supplement.Implementer.natural_count
#print axioms QIso.Supplement.Implementer.transported_count
#print axioms QIso.Supplement.Implementer.classified_cost
#print axioms QIso.Supplement.Threshold.copy_index
#print axioms QIso.Supplement.primitive_with_index
#print axioms QIso.Supplement.TableWeight.index_square
#print axioms QIso.Supplement.StandardSocles.OutsideOuter.remaining
#print axioms QIso.Supplement.QuotientGate.soluble_image
#print axioms QIso.Supplement.QuotientGate.at_base
#print axioms QIso.Supplement.QuotientGate.transversal
#print axioms QIso.Supplement.QuotientGate.uniform
#print axioms QIso.Supplement.QuotientGate.restriction
#print axioms QIso.Supplement.Panels.Chambers.Sizes.count
#print axioms QIso.Supplement.Panels.Chambers.Sizes.outer
#print axioms QIso.Supplement.Panels.Chambers.Sizes.odd
#print axioms QIso.Supplement.Panels.Chambers.Sizes.even
#print axioms QIso.Supplement.Panels.Chambers.Sizes.twisted
#print axioms QIso.Supplement.Amplification.Model.degree
#print axioms QIso.Supplement.Shears.Direction.paired
#print axioms QIso.Supplement.QuadraticLabels.Frame.degree
#print axioms QIso.Supplement.QuadraticLabels.Frame.power
#print axioms QIso.Supplement.CentralCoordinates.Array.Moves.certificate
#print axioms QIso.Supplement.Inputs.of_fusion
#print axioms QIso.Supplement.Inputs.of_bases
#print axioms QIso.Supplement.BaseInput.order
#print axioms QIso.Supplement.BaseInput.test
#print axioms QIso.Supplement.Inputs.of_sections
#print axioms QIso.Supplement.AutCover.residual
#print axioms QIso.Supplement.Sections.Occurs.le
#print axioms QIso.Supplement.Inputs.of_simple_order
#print axioms QIso.Supplement.OrderTest.bound
#print axioms QIso.Supplement.SLImage.split
#print axioms QIso.Supplement.SL.kernel
#print axioms QIso.Supplement.ProjectiveLine.direct
#print axioms QIso.Supplement.SLImage.order
#print axioms QIso.Supplement.SLImage.solvable
#print axioms QIso.Supplement.Simplicity.linear_simple
#print axioms QIso.Supplement.Simplicity.polar_simple
#print axioms QIso.Supplement.ClassicalFrom.simple
#print axioms QIso.Supplement.Classical.derived_pair
#print axioms QIso.Supplement.PolarPair.derived_pair
#print axioms QIso.Supplement.PolarPair.pair
#print axioms QIso.Supplement.ClassicalFrom.pair
#print axioms QIso.Supplement.LargeClassical.pair
#print axioms QIso.Supplement.LinearImage.model
#print axioms QIso.Supplement.AltAction.pair
#print axioms QIso.Supplement.AltAction.solvable
#print axioms QIso.Supplement.Faces.index
#print axioms QIso.Supplement.Outer.classical_five
#print axioms QIso.Supplement.Outer.classical_series
#print axioms QIso.Supplement.RankThree.pair
#print axioms QIso.Supplement.Pivot.ternary
#print axioms QIso.Supplement.Mirror.four_small
#print axioms QIso.Supplement.Mirror.five_small
#print axioms QIso.Supplement.small_generators
#print axioms QIso.Supplement.MinusSix.six
#print axioms QIso.Supplement.ClassicalFrom.generators
#print axioms QIso.Supplement.Hexagon.Pinned.pair
#print axioms QIso.Supplement.Hexagon.split_pair
#print axioms QIso.Supplement.Hexagon.cubic_pair
#print axioms QIso.Supplement.Hexagon.Covered.test
#print axioms QIso.Supplement.Hexagon.Covered.solvable
#print axioms QIso.Supplement.Hexagon.Gallery.estimate
#print axioms QIso.Supplement.Hexagon.RootModel.component
#print axioms QIso.Supplement.Hexagon.Relations.model
#print axioms QIso.Supplement.Hexagon.PositiveOrder.relations
#print axioms QIso.Supplement.Hexagon.Gallery.positive_unique
#print axioms QIso.Supplement.Hexagon.Gallery.split_simple
#print axioms QIso.Supplement.Hexagon.Gallery.cubic_simple
#print axioms QIso.Supplement.Hexagon.Relations.cardinal
#print axioms QIso.Supplement.Hexagon.Relations.cubic_explicit
#print axioms QIso.Supplement.Hexagon.Relations.split_explicit
#print axioms QIso.Supplement.SimplyLaced.Planes.model
#print axioms QIso.Supplement.SimplyLaced.Planes.explicit
#print axioms QIso.Supplement.SimplyLaced.Planes.injective
#print axioms QIso.Supplement.SimplyLaced.Planes.pair
#print axioms QIso.Supplement.SimplyLaced.Planes.outer
#print axioms QIso.Supplement.SimplyLaced.Planes.test
#print axioms QIso.Supplement.SimplyLaced.Planes.component
#print axioms QIso.Supplement.SimplyLaced.SimpleMaps.faithful
#print axioms QIso.Supplement.SimplyLaced.model_iff_rankTwo
#print axioms QIso.Supplement.SimplyLaced.model_iff_local
#print axioms QIso.Supplement.SimplyLaced.RankTwo.motion
#print axioms QIso.Supplement.SimplyLaced.LocalData.exists_cartan
#print axioms QIso.Supplement.SimplyLaced.Model.pair
#print axioms QIso.Supplement.SimplyLaced.Model.outer
#print axioms QIso.Supplement.SimplyLaced.Model.test
#print axioms QIso.Supplement.SimplyLaced.Model.component
#print axioms QIso.Supplement.SimplyLaced.Model.power
#print axioms QIso.Supplement.SimplyLaced.LocalData.pair
#print axioms QIso.Supplement.SimplyLaced.LocalData.degree
#print axioms QIso.Supplement.SimplyLaced.LocalData.power
#print axioms QIso.Supplement.MixedPair.Pinned.pair
#print axioms QIso.Supplement.MixedPair.Axes.Path.pair_binary
#print axioms QIso.Supplement.SimplyLaced.Pinned.pair
#print axioms QIso.Supplement.PairInput.full
#print axioms QIso.Supplement.SchreierInput.full
#print axioms QIso.Supplement.Implementer.realized_bound
#print axioms QIso.Supplement.Isometry.derived_bound
#print axioms QIso.Supplement.PolarModel.restriction
#print axioms QIso.Supplement.PolarModel.natural
#print axioms QIso.Supplement.PolarModel.large_polar
#print axioms QIso.Supplement.LargeClassical.representation
#print axioms QIso.Supplement.LinearModel.natural
#print axioms QIso.Supplement.LinearModel.large_linear
#print axioms QIso.Supplement.LinearModel.extended
#print axioms QIso.Supplement.NonalternatingInput.restrict
#print axioms QIso.Supplement.Alternating.large_deleted
#print axioms QIso.Supplement.SmallBaseInput.restrict
#print axioms QIso.Supplement.large_alternatives
#print axioms QIso.Supplement.Matrix.inner
#print axioms QIso.Supplement.Matrix.Frame.force_section
#print axioms QIso.Supplement.small_index
#print axioms QIso.Supplement.primitive_of_classification
#print axioms QIso.Supplement.automorphisms_of_generators
#print axioms QIso.Supplement.Recognition.identify
#print axioms QIso.Supplement.recognize_rows
#print axioms QIso.Supplement.Realization.generators
#print axioms QIso.Supplement.matrix_automorphisms
#print axioms QIso.Supplement.projective_law
#print axioms QIso.Supplement.projective_of_rows
#print axioms QIso.Supplement.Inputs.representations
#print axioms QIso.Supplement.Inputs.concrete
#print axioms QIso.Supplement.Inputs.colored
#print axioms QIso.Supplement.Inputs.certified
#print axioms QIso.Supplement.Inputs.groups
#print axioms QIso.Supplement.Inputs.allOrders
#print axioms QIso.Supplement.Inputs.withVerificationCounts
#print axioms QIso.Supplement.Inputs.grids
#print axioms QIso.Supplement.Inputs.range
#print axioms QIso.Supplement.Inputs.finiteColors
