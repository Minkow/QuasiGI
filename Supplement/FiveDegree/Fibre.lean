import Supplement.FiveDegree.Axis
import Supplement.FiveDegree.Rows

/-!
# Fibres of two linear coordinates in dimension three

Fix both hyperbolic coordinates and one level. The remaining
coordinate has a prescribed self-pairing on a regular line. For
the identity involution there are at most two solutions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

variable (P : Pair O)
local notation "R" => P.part.rest

theorem read_eq {x y : V} (a : O.B x P.u = O.B y P.u) (b : O.B x P.v = O.B y P.v) :
    P.read x = P.read y := by
  rw [P.coords,P.coords,O.swap x P.v,O.swap x P.u,O.swap y P.v,O.swap y P.u,a,b]

theorem project_pair [Finite V] (d : finrank K V = 3) (f : ∀ c, O.s.σ c = c) {x y : V}
    (a : P.read x = P.read y) (h : O.B x x = O.B y y) :
    P.project x = P.project y ∨ P.project x = -P.project y := by
  have e := P.rank
  apply line_level P.residual (by omega) f
  have b := P.part.separate (P.read x) (P.read x) (P.project x) (P.project x)
  have c := P.part.separate (P.read y) (P.read y) (P.project y) (P.project y)
  rw [P.recover,h,a] at b
  rw [P.recover] at c
  exact add_left_cancel (b.symm.trans c)

variable [Finite V]
theorem pair_bound (d : finrank K V = 3) (f : ∀ c, O.s.σ c = c)
    {A : Type w} [Finite A] {T : Type u} [Finite T] (r : A → V) (i : Function.Injective r)
    (j : A → T) (t : ∀ x y, j x = j y → P.read (r x) = P.read (r y))
    (a : ∀ x y, O.B (r x) (r x) = O.B (r y) (r y)) :
    Nat.card A ≤ Nat.card T * 2 := by
  letI := Fintype.ofFinite T
  have b (u : T) : Nat.card {x // j x = u} ≤ 2 := by
    let g (x : {x // j x = u}) : R := P.project (r x.val)
    have k (x y : {x // j x = u}) : P.read (r x.val) = P.read (r y.val) :=
      t _ _ (x.property.trans y.property.symm)
    apply card_pair g
    · intro x y e
      apply Subtype.ext
      apply i
      exact (P.recover (r x.val)).symm.trans
        ((congrArg P.part.split (Prod.ext (k x y) e)).trans (P.recover (r y.val)))
    exact fun x y => project_pair P d f (k x y) (a _ _)
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv j),Nat.card_sigma]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun t _ => b t)
  rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul] at e
  exact e

end QIso.Supplement.FiveDegree
