import Supplement.NormCircle.Tail
import Supplement.RankOne.Plane

/-!
# The cone over an anisotropic line or plane

After scaling one hyperbolic coordinate the quadratic form
is a determinant. Its anisotropic part is a field norm. The
base field itself, with the square map, covers a residual line.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Conic
open Module Submodule Subgroup Polar Isometry PolarPair
open Recognition SmallRank Hyperbolic
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O}
  {F : Type v} [Field F] [Algebra K F]

structure Data (P : Pair O) (F : Type v) [Field F] [Algebra K F] where
  fixed : ∀ c, O.s.σ c = c
  i : F ≃ₗ[K] P.part.rest
  bar : F ≃ₗ[K] F
  invol : ∀ x, bar (bar x) = x
  unit : bar 1 = 1
  product : ∀ x y, bar (x*y) = bar x * bar y
  n : F →* K
  origin : n 0 = 0
  norm : ∀ x, x * bar x = algebraMap K F (n x)
  m : K
  mn : m ≠ 0
  form : ∀ x, O.N (i x).val = m * n x
  τ : K
  tn : τ ≠ 0
  polar : ∀ a b, O.N (a+b) = O.N a + O.N b + τ * O.B a b

namespace Data
variable (D : Data P F)

def p : K := -D.m / D.τ
theorem pn : D.p ≠ 0 := div_ne_zero (neg_ne_zero.mpr D.mn) D.tn

def off : F →ₗ[K] V := P.part.rest.subtype.comp D.i.toLinearMap

theorem first (z : F) : O.B P.u (D.off z) = 0 := by
  have t := (P.part.orth _).mp (D.i z).property (1,0)
  change O.B ((1 : K) • P.u + (0 : K) • P.v) (D.off z) = 0 at t
  simpa only [one_smul,zero_smul,add_zero] using t

theorem second (z : F) : O.B P.v (D.off z) = 0 := by
  have t := (P.part.orth _).mp (D.i z).property (0,1)
  change O.B ((0 : K) • P.u + (1 : K) • P.v) (D.off z) = 0 at t
  simpa only [one_smul,zero_smul,zero_add] using t

include D in
theorem uv : O.B P.u P.v = 1 := by
  apply mul_left_cancel₀ D.tn
  have a := D.polar P.u P.v
  rw [add_comm P.u,D.polar,P.vu] at a
  exact add_left_cancel (a.symm.trans (by rw [add_comm (O.N P.v)]))

theorem null_iff (x : V) : O.N x = 0 ↔ Singular O x := by
  refine ⟨O.vanishes,fun z => ?_⟩
  unfold Model.N
  rw [z.2,z.1,ite_self]

def vec (x y : F) : V := (D.p * D.n x) • P.u + D.n y • P.v + D.off (x * D.bar y)

theorem left (x y : F) : O.B P.u (D.vec x y) = D.n y := by
  rw [vec,O.B.add,O.B.add,D.first,O.B.scale,P.uu,O.B.scale,D.uv,mul_zero,
    zero_add,mul_one,add_zero]

theorem right (x y : F) : O.B P.v (D.vec x y) = D.p * D.n x := by
  rw [vec,O.B.add,O.B.add,D.second,O.B.scale,P.vu,O.B.scale,P.vv,mul_one,
    mul_zero,add_zero,add_zero]

theorem conjugate (x : F) : D.n (D.bar x) = D.n x := by
  apply (algebraMap K F).injective
  rw [←D.norm,←D.norm,D.invol,mul_comm]

theorem cone (x y : F) : Singular O (D.vec x y) := by
  have a : O.N P.u = 0 := (null_iff _).mpr ⟨P.uu,P.qu⟩
  have b : O.N P.v = 0 := (null_iff _).mpr ⟨P.vv,P.qv⟩
  have t : D.τ*D.p = -D.m := by rw [p,mul_div_cancel₀ _ D.tn]
  have h (z : F) : O.N (D.off z) = D.m * D.n z := D.form z
  apply (null_iff _).mp
  rw [vec,D.polar,D.polar,h,map_mul,D.conjugate,O.homogeneous,O.homogeneous,a,b,
    O.B.add_left,O.B.scale_left,O.B.scale_left,O.B.scale_left,D.first,D.second,
    O.B.scale,D.uv,O.twist,D.fixed]
  linear_combination (D.n x * D.n y) * t

end Data

end QIso.Supplement.Conic
