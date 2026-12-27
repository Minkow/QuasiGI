import Supplement.RootSimple.Collapse
import Supplement.RootSimple.Equal
import Supplement.RootSimple.Outside

/-!
# After the long root vanishes

In the quotient C coincides with A. Its bracket with D
vanishes, so the short reflection centralizes the image of
A. Inversion of the short character now finishes the proof.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {H : Type v} [Group H]
variable {P : Coordinates K F G} {π : G →* H}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G] [Finite K] [Finite F]

omit [Finite K] [Finite F] in
theorem short_fixed (h : ∀ y, π (P.B y) = 1) (x : K) :
    π (MulAut.conj P.short.s (P.A x)) = π (P.A x) := by
  have f (a : K) : π (P.C a) = π (P.A a) := killed_conj (kill_reflection P.long h) _
  have l (z : F) : π (P.Z z) = 1 := by
    rw [Coordinates.Z,Coordinates.E,apply_conj,apply_conj,h,map_one,map_one]
  obtain ⟨z,v⟩ := S.cd_coeff x 1
  have k := congrArg π v
  rw [map_commutatorElement,f,l] at k
  have t : π (P.D 1) = π (MulAut.conj P.short.s (P.A 1)) := by
    rw [Coordinates.D,apply_conj,f,apply_conj]
  have a : Commute (π (P.A 1)) (π (P.A x)) := by
    apply Commute.map
    change P.short.X 1 * P.short.X x = P.short.X x * P.short.X 1
    rw [←P.short.plus,←P.short.plus,add_comm]
  have r : P.short.s = P.A 1 * MulAut.conj P.short.s (P.A 1) * P.A 1 := by
    rw [Coordinates.A,MulAut.conj_apply,Axis.s,P.short.reflect,mul_inv_cancel_right]
    rfl
  have e : π P.short.s = π (P.A 1) * π (P.D 1) * π (P.A 1) := by
    rw [t,←map_mul,←map_mul]
    exact congrArg π r
  rw [apply_conj,e]
  exact ((a.mul_left (commutatorElement_eq_one_iff_commute.mp k).symm).mul_left a).mul_inv_cancel

theorem even_kernel [CharP F 2] (n : π.ker ≠ ⊥) : π.ker = ⊤ := by
  obtain ⟨_,_,i,R,o⟩ := S.placed
  obtain ⟨j,h⟩ := R.gallery.identify_turn n
  have b : ∀ y, π (P.B y) = 1 := by
    by_cases e : j = i
    · rw [e,←o.long,o.oneB] at h
      exact S.from_long h
    have t : j = !i := by cases i <;> cases j <;> simp_all
    rw [t,←o.short,o.oneA] at h
    exact S.from_short h
  exact S.span (S.short_zero (S.short_fixed b)) b

end Apartment

end QIso.Supplement.Hexagon
