import Supplement.OctagonWeights.Centers

/-!
# Pointwise action on the middle central line

A linear scalar of square one is trivial in characteristic
two. No centralizer assumption on the middle line is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

theorem Link.Arc.fixed [Finite F] (D : P.Arc) (t : F) :
    MulAut.conj P.B.s (P.B3.C.X t) = P.B3.C.X t := by
  have h : MulAut.conj P.B.s (P.B3.C.X 1) ∈ P.B3.pos := by
    rw [←D.reflected_middle]
    exact move_intro _ (P.B3.contained (P.B3.C.mem 1))
  obtain ⟨c,e⟩ := P.B3.C.member
    (P.B3.in_line h (by rw [←map_mul,Line.twice,map_one]))
  have s (x : F) : MulAut.conj P.B.s (P.B3.C.X x) = P.B3.C.X (x*c) := by
    by_cases n : x = 0
    · simp [n]
    obtain ⟨g,hg,d⟩ := P.scale_middle (Units.mk0 x n)
    change ∀ t, MulAut.conj g (P.B3.C.X t) = P.B3.C.X (x*t) at d
    have u := d 1
    rw [mul_one] at u
    rw [←u,←MulAut.mul_apply,←map_mul,hg.symm.eq,map_mul,MulAut.mul_apply,←e,d]
  have k : c^2 = 1 := by
    apply P.B3.C.faithful
    rw [sq,←s,e,←MulAut.mul_apply,←map_mul,P.B.involution,map_one,MulAut.one_apply]
  have a : c = 1 := by simpa [CharTwo.neg_eq] using sq_eq_one_iff.mp k
  rw [s,a,mul_one]

end QIso.Supplement.Octagon
