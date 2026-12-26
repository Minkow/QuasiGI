import Supplement.Recognition.PolarRoot
import Quasigroup.WittRestrict

/-!
# Singular generators for a perpendicular hyperplane

The vector defining the hyperplane need not be singular. Split off
a hyperbolic plane in the hyperplane and use its two endpoints to
correct the norm of the projected vector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable (P : Pair O)
local notation "R" => P.part.rest

theorem singular_u : Singular O P.u := ⟨P.uu,P.qu⟩

theorem nz_u : P.u ≠ 0 := fun h => one_ne_zero (P.vu.symm.trans (by rw [h,O.B.zero_right]))

theorem left (z : R) : O.B P.u z.val = 0 := by
  have e := (P.part.orth _).mp z.property (1,0)
  change O.B ((1 : K) • P.u + (0 : K) • P.v) z.val = 0 at e
  rwa [one_smul,zero_smul,add_zero] at e

theorem right (z : R) : O.B P.v z.val = 0 := by
  have e := (P.part.orth _).mp z.property (0,1)
  change O.B ((0 : K) • P.u + (1 : K) • P.v) z.val = 0 at e
  rwa [one_smul,zero_smul,zero_add] at e

end QIso.Supplement.FullDegree

namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x w : V}

theorem perp_span [Finite V] [Finite K] (hi : 5 ≤ finrank K V)
    (U : Submodule K V) (a : ∀ v, Singular O v → O.B x v = 0 → v ∈ U)
    (e : O.B x w = 0) : w ∈ U := by
  obtain ⟨P,l,k⟩ := spare O (K ∙ x) (by have := size_line K x; omega)
  have u := O.B.flip_zero (l _ (mem_span_singleton_self x))
  have v := O.B.flip_zero (k _ (mem_span_singleton_self x))
  have f := a _ (singular_u P) u
  have g := a _ ⟨P.vv,P.qv⟩ v
  let z := P.project w
  have h : (P.read w).1 • P.u + (P.read w).2 • P.v + z.val = w := by
    have t := P.recover w
    rw [P.part.apply] at t
    exact t
  have p : O.B x z.val = 0 := by
    rw [←h,O.B.add,O.B.add,O.B.scale,O.B.scale,u,v,mul_zero,mul_zero,add_zero,zero_add] at e
    exact e
  obtain ⟨c,b,q⟩ := correct_norm O P z.val (left P z) (right P z) 0
  have r := a (z.val+(P.v+c•P.u)) ⟨b.trans (origin O).1,q.trans (origin O).2⟩
    (by rw [O.B.add,O.B.add,O.B.scale,p,v,u,mul_zero,add_zero,zero_add])
  have t := U.add_mem g (U.smul_mem c f)
  exact h ▸ U.add_mem (U.add_mem (U.smul_mem _ f) (U.smul_mem _ g)) ((U.add_mem_iff_left t).mp r)

end QIso.Supplement.Recognition
