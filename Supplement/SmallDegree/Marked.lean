import Supplement.SmallDegree.Weights
import Supplement.SmallDegree.Six

/-!
# Binary actions with a quadratic marking

An orbit of size greater than four gives a three-space of labels.
For shorter orbits the repeated trivial character saves a quarter
of the cost. Both arguments give degree at least 36.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V]

variable [Finite K] {X : Type w} [MulAction (Recognition.Derived O) X] [Finite X]
open MulAction
variable (d : finrank K V = 8) (q : Nat.card K = 2)

include d q

theorem marked_large (m : O.marked = true) (x : X)
    (b : 4 < (stabilizer (group P) x).index) : 36 ≤ Nat.card X := by
  have w : width O = 1 := by
    letI : Subsingleton (Parameters O) := ⟨fun a b =>
      Subtype.ext ((a.property.2 m).trans (b.property.2 m).symm)⟩
    letI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
    exact Nat.card_unique
  have e := P.rank
  obtain ⟨L,l,S,h,t⟩ := large_labels P (by omega) (binary_prime q) x (l := 2)
    (by rw [q,w]; exact b)
  exact (three_space (O := P.residual) q (by omega) m l S t).trans h

include P in
theorem marked (m : O.marked = true) (a : ¬Flat O)
    (k : (toPermHom (Recognition.Derived O) X).ker ≤ Subgroup.center (Recognition.Derived O)) :
    36 ≤ Nat.card X := by
  by_cases b : ∀ x : X, (stabilizer (group P) x).index ≤ 4
  · have e := P.rank
    have u := weighted P (by omega) (Or.inl a) k b (six P.residual q (by omega))
    omega
  push_neg at b
  obtain ⟨x,h⟩ := b
  exact marked_large P d q m x h

end QIso.Supplement.SmallDegree
