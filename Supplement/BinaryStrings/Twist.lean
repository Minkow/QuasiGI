import Supplement.BinaryStrings.Characters

/-!
# Producing the quadratic shears

Conjugate the initial relation by the long diagonal. The
parameter squares, and the square map is onto in the
finite ground field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}

theorem square_unit [CharP F 2] [Finite F] {t : F} (h : t ≠ 0) :
    ∃ a : Fˣ, (a:F)^2 = t := by
  obtain ⟨b,e⟩ := Finite.surjective_of_injective (frobenius F 2).injective t
  change b^2 = t at e
  have k : b ≠ 0 := by intro z; rw [z,zero_pow (by decide : 2 ≠ 0)] at e; exact h e.symm
  exact ⟨Units.mk0 b k,e⟩

namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]
include s

theorem scaled {a : Fˣ} (h : (P.axis B).X (a:F) = r.d 1) (b : Fˣ) (x : F) :
    ⁅(P.axis B).X ((b:F)^2*(a:F)),(direction P).X x⁆ =
      r.companion ((b:F)^2*x) * r.line (ofAdd ((b:F)^2*x^2)) := by
  have v : MulAut.conj ((P.axis B).scale b) (r.d 1) = (P.axis B).X ((b:F)^2*(a:F)) := by
    rw [←h,(Weight.diagonal (P.axis B) b).pos,Units.val_pow_eq_pow_val]
  have w : MulAut.conj ((P.axis B).scale b) ((direction P).X (b*x)) = (direction P).X x := by
    rw [low_B s,←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  have k (u : F) : MulAut.conj ((P.axis B).scale b) (r.line (ofAdd u)) = r.line (ofAdd u) :=
    (T.scale_center (i := B) rfl b (r.mem _)).mul_inv_cancel
  rw [←v,←w,←map_commutatorElement,r.product_reverse s,map_mul,r.high_B s,k,mul_pow,←mul_assoc,
    ←pow_two]

theorem shear (t : F) :
    ∃ g ∈ (P.axis B).pos, ∀ x : F, MulAut.conj g ((direction P).X x) =
      (direction P).X x * r.companion (t*x) * r.line (ofAdd (t*x^2)) := by
  obtain ⟨a,h⟩ := r.initial
  refine ⟨(P.axis B).X (t*(a:F)),(P.axis B).X_mem _,fun x => ?_⟩
  by_cases n : t = 0
  · have j := r.root_product 0
    rw [Axis.zero,commutatorElement_one_left,zero_pow (by decide : 2 ≠ 0),
      show ofAdd (0:F) = 1 from rfl,map_one,mul_one] at j
    rw [n,zero_mul,Axis.zero,map_one,zero_mul,zero_mul,←j,show ofAdd (0:F) = 1 from rfl,
      map_one,mul_one,mul_one]
    rfl
  obtain ⟨b,rfl⟩ := square_unit n
  have k := (r.companion_commute s x ((b:F)^2*x)).mul_right
    (StringLaw.quiet (T.central V.minus_layer.pos) (r.mem ((b:F)^2*x^2))
      (T.direction_pos.le ((direction P).X_mem x))).symm
  rw [Pin.subtract,r.scaled s h,←k.eq,mul_assoc]

end Data.Family

end QIso.Supplement.TwoLengths
