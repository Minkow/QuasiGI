import Supplement.BinaryStrings.Weights
import Supplement.BinaryStrings.Companion

/-!
# Matching the two characters on the middle edge

The long diagonal has inverse characters on the two
short groups. So does the short simple diagonal, with
the roles of the two groups exchanged.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}

theorem low_B (s : Split P) (a : Fˣ) (x : F) :
    MulAut.conj ((P.axis B).scale a) ((direction P).X x) =
      (direction P).X (↑(a⁻¹)*x) := by
  have h : ((id a)⁻¹)^2 * (a⁻¹*a^2) * 1 = a⁻¹ := by
    rw [id_eq,mul_one,pow_two,pow_two,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
  exact (low_weight s (s.all.two a) x).trans (by rw [h])

theorem low_C (s : Split P) (a : Fˣ) (x : F) :
    MulAut.conj ((P.axis C).scale a) ((direction P).X x) =
      (direction P).X (a*x) := by
  have h : (a^2)^2 * (1*(a^2)⁻¹) * a⁻¹ = a := by
    rw [one_mul,pow_two,mul_inv_cancel_right,pow_two,mul_inv_cancel_right]
  exact (low_weight s (s.all.three a) x).trans (by rw [h])

namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]
include s

theorem upper_character {g : G} {a b : Fˣ} (w : Weight (axes P).B g b)
    (m : ∀ x, MulAut.conj g ((direction P).X x) = (direction P).X (a*x)) (x : F) :
    MulAut.conj g (r.companion x) = r.companion (↑(b*a) * x) := by
  obtain ⟨t,h⟩ := r.initial
  have u : Weight (P.axis B) g b := w
  rw [←r.interchange s h,←r.interchange s h,through_turn u,map_mul,MulAut.mul_apply,m,low_B s,
    inv_inv,Units.val_mul,mul_assoc]

theorem high_B (a : Fˣ) (x : F) :
    MulAut.conj ((P.axis B).scale a) (r.companion x) = r.companion (a*x) := by
  have h := r.upper_character s (s.all.two a).two (low_B s a) x
  rw [pow_two,mul_inv_cancel_right] at h
  exact h

theorem high_C (a : Fˣ) (x : F) :
    MulAut.conj ((P.axis C).scale a) (r.companion x) = r.companion (↑(a⁻¹)*x) := by
  have h := r.upper_character s (s.all.three a).two (low_C s a) x
  rw [pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at h
  exact h

end Data.Family

end QIso.Supplement.TwoLengths
