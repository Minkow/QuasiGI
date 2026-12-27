import Supplement.SmallDegree.Central
import Supplement.SmallRank.Scale

/-!
# Dilation of the scalar subgroup in characteristic two

A commutator supplies a square on the first axis. Its action on
the long-root parameter is by a fourth power. These give distinct
maps for all nonzero field elements in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic Index
variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V]

omit [Finite K] [Finite V] in
theorem identity (P : Pair O) (h : Flat O) (a : K) : O.s.σ a = a := by
  have e := (SmallDegree.all_admit P h 1).equation
  rw [map_one,one_mul] at e
  rw [(SmallDegree.all_admit P h a).equation,←e,mul_one]

omit [Finite K] [Finite V] in
theorem fourth (c : (2 : K) = 0) {a b : Kˣ} (m : (a : K)^4 = (b : K)^4) : a = b := by
  have i {x y : K} (j : x^2 = y^2) : x = y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with u|u
    · exact u
    rw [u]
    exact neg_eq_of_add_eq_zero_right (by rw [←two_mul,c,zero_mul])
  apply Units.ext
  apply i
  apply i
  rw [←pow_mul,←pow_mul]
  exact m

def torus (P : Pair O) (h : Flat O) (a : Kˣ) : Recognition.Derived O :=
  ⟨_,LowPolar.derived P a (identity P h _)⟩

omit [Finite K] in
theorem normalizes (h : Flat O) (a : Kˣ) (g : Recognition.Derived O) (m : g ∈ group P) :
    torus P h a * g * (torus P h a)⁻¹ ∈ group P := by
  obtain ⟨w,t,s⟩ := data P ⟨g,m⟩
  have e := s.conj (LowPolar.preserve P (a^2) (identity P h _))
  rw [LowPolar.first,SmallRank.axis_perp P _ _ (left P w) (right P w)] at e
  exact ⟨O.s.σ ((a^2 : Kˣ) : K) • w,_,e.scale⟩

def act (h : Flat O) (a : Kˣ) (g : group P) : group P :=
  ⟨_,normalizes P h a _ g.property⟩

omit [Finite K] in
theorem onto (h : Flat O) (a : Kˣ) : Function.Surjective (act P h a) := by
  letI := Implementer.finiteLinear K V
  apply Finite.surjective_of_injective
  intro g j e
  have u : torus P h a * g.val * (torus P h a)⁻¹ =
      torus P h a * j.val * (torus P h a)⁻¹ := congrArg Subtype.val e
  exact Subtype.ext (mul_left_cancel (mul_right_cancel u))

omit [Finite K] in
theorem scale (h : Flat O) (a : Kˣ) {g : group P} {t : K}
    (l : Long O P.u t g.val.val) :
    Long O P.u (t*(a : K)^4) (act P h a g).val.val := by
  have e := l.conj (LowPolar.preserve P (a^2) (identity P h _))
  rw [LowPolar.first] at e
  have j := e.scale
  rw [identity P h,show ((a^2 : Kˣ) : K) = (a:K)^2 by rw [pow_two,Units.val_mul,pow_two],
    show t*(a : K)^2*a.val^2 = t*(a : K)^4 by ring] at j
  exact j

end QIso.Supplement.RankTwo
