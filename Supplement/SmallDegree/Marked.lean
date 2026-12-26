import Supplement.SmallDegree.Labels
import Supplement.SmallDegree.Six
import Supplement.SmallDegree.Narrow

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
  let A := stabilizer (group P) x
  let L := annihilator P q A
  have w : width O = 1 := by
    letI : Subsingleton (Parameters O) := ⟨fun a b =>
      Subtype.ext ((a.property.2 m).trans (b.property.2 m).symm)⟩
    letI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
    exact Nat.card_unique
  have a := b.trans_le (index_bound P q A)
  rw [w,mul_one] at a
  have l : 3 ≤ finrank K L := by
    change 4 < Nat.card L at a
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L),q] at a
    by_contra! t
    exact a.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank K L ≤ 2 by omega))
  have e := P.rank
  apply le_trans _ (capacity P X (by omega) q)
  apply three_space (O := P.residual) q (by omega) m l
  intro u h n
  exact saturated P X (by omega) (included P q X x h) n

include P in
theorem marked (m : O.marked = true) (a : ¬Flat O)
    (k : (toPermHom (Recognition.Derived O) X).ker ≤ Subgroup.center (Recognition.Derived O)) :
    36 ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  have hi : 7 ≤ finrank K V := by omega
  by_cases b : ∀ x : X, (stabilizer (group P) x).index ≤ 4
  · obtain ⟨x,h⟩ := Index.moved (FullDegree.visible P hi) k
    obtain ⟨Z,_,_,c,χ,n⟩ := Index.find (class_two P) x h
    obtain ⟨f,l,j,y,nz,r⟩ := vector P hi χ.val (constant P hi a _) c n
    have e := P.rank
    have t : 28 ≤ Nat.card (Support (group P) X Z) :=
      (six P.residual q (by omega) y).trans (shell_support P hi χ l j y nz r)
    have u := short_orbits c b
    omega
  push_neg at b
  obtain ⟨x,h⟩ := b
  exact marked_large P d q m x h

end QIso.Supplement.SmallDegree
