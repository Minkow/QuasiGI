import Supplement.AffinePolar.Scalars
import Supplement.RankTwo.Coefficients

/-!
# Detecting a scalar on a hyperbolic plane

The two singular axes alone do not suffice. Linearity on one
axis, together with a third singular direction, forces the scalar
on the other axis. This argument also works in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

theorem Fixed.on_plane [Finite V] {f : V →+ V} (h : Fixed O f)
    (d : finrank K V = 2) (P : Pair O) (s : LowPolar.SplitCase O)
    (axis : ∀ t : K, f (t • P.v) = t • f P.v) :
    ∃ a : K, ∀ x, f x = a • x := by
  have u : Singular O P.u := ⟨P.uu,P.qu⟩
  have v : Singular O P.v := ⟨P.vv,P.qv⟩
  obtain ⟨c,n,l⟩ := RankOne.partner_parameter P s
  have r := (admissible_iff u v P.vu c).mpr l
  obtain ⟨a,k⟩ := h.dir _ v
  have av (t : K) : f (t • P.v) = a • (t • P.v) := by rw [axis,k,smul_comm]
  have au (t : K) : f (t • P.u) = a • (t • P.u) := by
    by_cases e : t = 0
    · rw [e,zero_smul,map_zero,smul_zero]
    have m : Singular O ((t/c) • P.v + t • P.u) := by
      simpa only [smul_add,smul_smul,div_mul_cancel₀ _ n] using r.scale (t/c)
    obtain ⟨b,p⟩ := h.dir _ m
    rw [map_add,av,smul_add] at p
    have z : O.B P.u (t • P.u) = 0 := by rw [O.B.scale,u.1,mul_zero]
    have y : O.B P.u ((t/c) • P.v) ≠ 0 := by
      rw [O.B.scale]
      exact mul_ne_zero (div_ne_zero e n) (fun j => one_ne_zero (P.vu.symm.trans (O.B.flip_zero j)))
    have j := congrArg (O.B P.u) p
    simp only [O.B.add,O.B.scale,h.perp _ u _ z,u.1,mul_zero,add_zero] at j y
    have ab := mul_right_cancel₀ y j
    subst b
    exact add_left_cancel p
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  have bot : P.part.rest = ⊥ := Submodule.finrank_eq_zero.mp (by have := P.rank; omega)
  refine ⟨a,fun x => ?_⟩
  have z : (P.project x).val = 0 := by
    simpa only [Submodule.mem_bot] using bot.le (P.project x).property
  conv_lhs => rw [←decomposition P x]
  rw [z,add_zero,map_add,au,av,←smul_add]
  congr 1
  simpa only [z,add_zero] using decomposition P x

end QIso.Supplement.AffinePolar
