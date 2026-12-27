import Supplement.Mirror.Line

/-!
# Moving a reflection axis onto the first hyperbolic plane

When the polar length is zero, a translation first makes the
pairing with the target nonzero. This also works for a marked
nonsingular axis in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

variable [Finite V] [Finite K]

theorem transfer (hi : PolarRange O) {w : P.part.rest} (n : w ≠ 0)
    (m : O.B.allowed w.val a) (b : O.marked = true → O.q w.val = a) :
    ∃ h ∈ fullGroup O, h w.val = P.v + a • P.u := by
  let y := P.v + a • P.u
  have e : O.B w.val w.val = O.B y y := by
    unfold y
    rw [m.2,O.B.add_left,O.B.add,O.B.add,O.B.scale_left,O.B.scale,O.B.scale,
      O.B.scale_left,P.vv,P.uu,P.vu,P.uv,O.twist,O.sign]
    ring
  have d : O.q w.val = O.q y := by
    cases k : O.marked with
    | false => rw [(O.plain k).1]; rfl
    | true =>
      unfold y
      rw [b k,(O.extra k).2.2,(O.extra k).2.1,P.qv,P.qu,O.B.scale,P.vu]
      ring
  have p : O.B y w.val = 0 := by
    unfold y
    rw [O.B.add_left,O.B.scale_left,left,right,mul_zero,zero_add]
  by_cases z : O.B w.val w.val = 0
  · obtain ⟨u,r⟩ := P.residual.unit n
    change O.B u.val w.val = 1 at r
    obtain ⟨g,i,t,l⟩ := residual_slide hi (singular_u P) (left P u)
    have c : g w.val = w.val + twist O • P.u := by
      rw [l,step,left,r,zero_smul,zero_add,mul_one,mul_zero,zero_smul,add_zero]
    have s : O.B y P.u = 1 := by
      unfold y
      rw [O.B.add_left,O.B.scale_left,P.vu,P.uu,mul_zero,add_zero]
    have k := inside O i
    have j : O.B (g w.val - y) (g w.val) ≠ 0 := by
      rw [O.B.sub_left,k.1,z,c,O.B.add,p,O.B.scale,s,mul_one,zero_add,zero_sub]
      exact neg_ne_zero.mpr (left_ne_zero_of_mul_eq_one (cancel O))
    obtain ⟨h,f,q,_⟩ := match_line ((k.1 _ _).trans e) ((k.2 _).trans d) j
    exact ⟨h*g,(fullGroup O).mul_mem f k,q⟩
  obtain ⟨h,f,q,_⟩ := match_line e d (by rwa [O.B.sub_left,p,sub_zero])
  exact ⟨h,f,q⟩

end QIso.Supplement.Mirror
