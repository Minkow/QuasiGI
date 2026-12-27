import Supplement.OvoidPanel.Wing
import Supplement.Fork.Scale

/-!
# The two weights of the common diagonal

Write σ for the Tits automorphism. On the linear root the two
coroots with parameter t have product character t/σ⁻¹(t). Its
right inverse takes a to a²σ(a). On the other root their product
acts trivially on the whole Suzuki group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

def back (S : Twist F) : Fˣ →* Fˣ := Units.map S.σ.symm.toMonoidHom

def crossChar (S : Twist F) : Fˣ →* Fˣ := MonoidHom.id _ * back S

def preimage (S : Twist F) : Fˣ →* Fˣ :=
  (powMonoidHom 2) * (Units.map S.σ.toMonoidHom)

theorem cross_val (a : Fˣ) : ↑(crossChar S a) = (a : F) * S.σ.symm a := rfl

theorem return_val (a : Fˣ) : ↑(preimage S a) = (a : F)^2 * S.σ a := by
  change (↑(a^2) : F) * S.σ a = _
  rw [Units.val_pow_eq_pow_val]

theorem recover (a : Fˣ) : preimage S a = a * back S (preimage S a) := by
  apply Units.ext
  change (↑(preimage S a) : F) = (a : F) * S.σ.symm (preimage S a)
  rw [return_val,map_mul,←S.twice,S.σ.symm_apply_apply,S.σ.symm_apply_apply]
  rw [S.twice,pow_two]
  ring

theorem left_val (a : Fˣ) :
    preimage S a ^ 2 * (crossChar S (preimage S a))⁻¹ = a := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  change preimage S a ^ 2 = a * (preimage S a * back S (preimage S a))
  rw [sq,mul_left_comm a,←recover]

theorem stretch_units (a b : Fˣ) (p : F × F) :
    stretch S a (stretch S b p) = stretch S (↑(a*b) : F) p :=
  stretch_mul S a b p

end QIso.Supplement.Octagon
