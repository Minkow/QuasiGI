import Supplement.TwoLengths.Chamber

/-!
# Descent and a uniform reversing power

The sum of the four weighted height drops is twice the norm.
Three turns of the ordered product give a linear operator
whose square is minus the identity.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

theorem lower {x : V} (h : x.pos) : ∃ i, (s i x).ht < x.ht := by
  by_contra! b
  have k : 0 < x.norm := by
    rcases h.1 with e|⟨e,_⟩
    · exact zero_lt_one.trans_eq e.symm
    omega
  obtain ⟨a,u,v,w⟩ := h.2
  have y : 2*x.norm =
      2*x.a * (x.ht - (s A x).ht) + 2*x.b * (x.ht - (s B x).ht) +
      x.c * (x.ht - (s C x).ht) + x.d * (x.ht - (s D x).ht) := by
    simp only [norm,ht,s]
    ring
  have z : 2*x.norm ≤ 0 := by
    rw [y]
    exact add_nonpos (add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by omega) (sub_nonpos.mpr (b A)))
      (mul_nonpos_of_nonneg_of_nonpos (by omega) (sub_nonpos.mpr (b B))))
      (mul_nonpos_of_nonneg_of_nonpos v (sub_nonpos.mpr (b C))))
      (mul_nonpos_of_nonneg_of_nonpos w (sub_nonpos.mpr (b D)))
  omega

def rotate (x : V) := s A (s B (s C (s D x)))
def half (x : V) : V :=
  ⟨x.a-x.d,2*x.a+x.b-x.c-x.d,2*x.a+2*x.b-x.c-2*x.d,2*x.a-x.d⟩

theorem first : rotate (e A) = e B := by rfl

theorem last : rotate (e C) = e D := by rfl

theorem formula (x : V) : rotate x =
    ⟨x.b-x.d,x.a+x.b-x.d,2*x.b-x.d,x.c-x.d⟩ := by
  ext <;> simp only [rotate,s] <;> ring

theorem cube (x : V) : rotate (rotate (rotate x)) = half x := by
  ext <;> simp only [formula,half] <;> ring

theorem reverse (x : V) : half (half x) = -x := by
  change half (half x) = V.mk (-x.a) (-x.b) (-x.c) (-x.d)
  ext <;> simp only [half] <;> ring

end V

end QIso.Supplement.TwoLengths
