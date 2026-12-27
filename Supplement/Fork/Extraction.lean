import Supplement.Fork.Scale
import Supplement.Hexagon.Pair

/-!
# Extracting a root group from two elements

Let t act with a primitive multiplier a. If its conjugate by n
commutes with t and acts with a multiplier different from one,
a commutator recovers a nonzero root element.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Extraction
variable (R : Axis K G) {n t : G} {a b : Kˣ}

theorem first (v : ∀ x, MulAut.conj (MulAut.conj n t) (R.X x) = R.X (b*x)) :
    MulAut.conj (R.X 1 * n) t = R.X (1-(b:K)) * MulAut.conj n t := by
  rw [map_mul,MulAut.mul_apply,MulAut.conj_apply,R.sub]
  have e := v 1
  rw [mul_one,MulAut.conj_apply] at e
  rw [←e,mul_inv_rev,mul_inv_rev,inv_inv,←mul_assoc,←mul_assoc,inv_mul_cancel_right]

theorem extract {H : Subgroup G} (m : t ∈ H) (h : R.X 1 * n ∈ H)
    (u : ∀ x, MulAut.conj t (R.X x) = R.X (a*x))
    (v : ∀ x, MulAut.conj (MulAut.conj n t) (R.X x) = R.X (b*x))
    (c : MulAut.conj t (MulAut.conj n t) = MulAut.conj n t) :
    R.X ((a:K)*(1-(b:K))-(1-(b:K))) ∈ H := by
  have e : MulAut.conj (R.X 1 * n) t ∈ H := H.mul_mem (H.mul_mem h m) (H.inv_mem h)
  rw [first R v] at e
  have k := H.mul_mem (H.mul_mem (H.mul_mem m e) (H.inv_mem m)) (H.inv_mem e)
  rw [←MulAut.conj_apply,map_mul,u,c,mul_inv_rev,←mul_assoc,mul_inv_cancel_right,←R.sub] at k
  exact k

theorem both {H : Subgroup G} (m : t ∈ H) (h : R.X 1 * n ∈ H)
    (u : ∀ x, MulAut.conj t (R.X x) = R.X (a*x))
    (v : ∀ x, MulAut.conj (MulAut.conj n t) (R.X x) = R.X (b*x))
    (c : MulAut.conj t (MulAut.conj n t) = MulAut.conj n t)
    (p : a ≠ 1) (q : b ≠ 1) (gen : ∀ z, z ∈ Submonoid.powers a) :
    n ∈ H ∧ R.pos ≤ H := by
  have g : (a:K)*(1-(b:K))-(1-(b:K)) ≠ 0 := by
    rw [←sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (fun e => p (Units.ext e)))
      (sub_ne_zero.mpr (fun e => q (Units.ext e.symm)))
  have t := R.orbit gen m u g (extract R m h u v c)
  refine ⟨(H.mul_mem_cancel_left (t 1)).mp h,?_⟩
  rintro _ ⟨x,rfl⟩
  exact t x

end Extraction

end QIso.Supplement.SimplyLaced
