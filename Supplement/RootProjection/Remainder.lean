import Supplement.RootIntervals.Cut

/-!
# Leading terms modulo a subgroup

Only the later factors belong to the subgroup. All uses of
multiplication specify exactly which normalizer is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {G : Type v} [Group G] {x y z : G} {N : Subgroup G}

def Leading (N : Subgroup G) (y x : G) : Prop := ∃ n ∈ N, y*n = x

theorem cocycle (x y z : G) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * MulAut.conj y ⁅x,z⁆ := by
  rw [commutatorElement_def,commutatorElement_def,commutatorElement_def,
    MulAut.conj_apply,mul_inv_rev]
  group

namespace Leading

theorem trans (h : Leading N x y) (k : Leading N y z) : Leading N x z := by
  obtain ⟨s,a,rfl⟩ := h
  obtain ⟨t,b,rfl⟩ := k
  exact ⟨_,mul_mem a b,(mul_assoc _ _ _).symm⟩

theorem unique {L : Subgroup G} (d : L ⊓ N = ⊥) (m : x ∈ L) (n : y ∈ L)
    (h : Leading N x z) (k : Leading N y z) : x = y := by
  obtain ⟨s,a,rfl⟩ := h
  obtain ⟨t,b,e⟩ := k
  have j : y⁻¹*x = t*s⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,←mul_assoc,e,mul_inv_cancel_right]
  have v : y⁻¹*x ∈ L ⊓ N := ⟨L.mul_mem (L.inv_mem n) m,by rw [j]; exact N.mul_mem b (N.inv_mem a)⟩
  rwa [d,mem_bot,inv_mul_eq_one,eq_comm] at v

theorem mul {a b : G} (u : y ∈ N.normalizer)
    (h : Leading N x a) (k : Leading N y b) : Leading N (x*y) (a*b) := by
  obtain ⟨s,r,rfl⟩ := h
  obtain ⟨t,v,rfl⟩ := k
  refine ⟨_,mul_mem ((mem_normalizer_iff''.mp u s).mp r) v,?_⟩
  group

theorem image {g : G} (n : ∀ a ∈ N, MulAut.conj g a ∈ N) (h : Leading N x y) :
    Leading N (MulAut.conj g x) (MulAut.conj g y) := by
  obtain ⟨s,r,rfl⟩ := h
  exact ⟨_,n s r,(map_mul _ _ _).symm⟩

theorem fixed {g : G} (n : g ∈ N.normalizer) (m : x ∈ N.normalizer)
    (k : ⁅g,x⁆ ∈ N) (h : Leading N x y) :
    Leading N x (MulAut.conj g y) := by
  refine Leading.trans (y := MulAut.conj g x) ?_
    (h.image (fun t v => (mem_normalizer_iff.mp n t).mp v))
  refine ⟨_,(mem_normalizer_iff''.mp m _).mp k,?_⟩
  rw [commutatorElement_def,MulAut.conj_apply]
  group

theorem square {g : G} (n : g ∈ N.normalizer) (m : y ∈ N.normalizer)
    (k : ⁅g,y⁆ ∈ N) (h : Leading N y ⁅x,g⁆) :
    Leading N (y*y) ⁅x,g*g⁆ := by
  rw [cocycle]
  exact mul m h (fixed n m k h)

end Leading

end QIso.Supplement.Octagon
