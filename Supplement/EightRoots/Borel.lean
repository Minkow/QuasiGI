import Supplement.EightRoots.Ascent
import Supplement.Bruhat.Positive

/-!
# The subgroup of the fixed chamber

The torus normalizes every root in the sequence. Its order
divides the square of the multiplicative group order even
without using injectivity of the coroot parametrization.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F}

namespace Link
variable (P : Link S G)

def borel := P.U ⊔ P.t.range

theorem U_le : P.U ≤ P.borel := le_sup_left
theorem T_le : P.t.range ≤ P.borel := le_sup_right

variable [Finite F]

omit [Finite F] in
theorem torus_dvd : Nat.card P.t.range ∣ Nat.card Fˣ ^ 2 := by
  rw [sq,←Nat.card_prod]
  exact Subgroup.card_range_dvd _

theorem odd : Nat.Coprime 2 (Nat.card P.t.range) :=
  ((Gallery.field_units F 2).pow_right 2).of_dvd_right P.torus_dvd

variable [Finite G]

theorem root_torus (i : Bool) (j : ℕ) : P.t.range ≤ (P.root i j).normalizer := by
  induction j generalizing i with
  | zero => exact P.torus_pos i
  | succ j ih =>
    intro t m
    have b : (P.turn i)⁻¹ * t * P.turn i ∈ P.t.range := by
      rw [←move_mem,move_iff.mpr (P.turn_normal i)]
      exact m
    have e := move_iff.mpr (ih (!i) b)
    apply move_iff.mp
    rw [P.next,←move_mul]
    have d := congrArg (move (P.turn i)) e
    rwa [←move_mul,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul] at d

theorem torus_normal : P.t.range ≤ P.U.normalizer := by
  intro t m
  apply move_iff.mp
  change P.U.map (MulAut.conj t).toMonoidHom = P.U
  unfold U segment
  simp only [Subgroup.map_iSup]
  exact iSup_congr fun j => iSup_congr fun _ => move_iff.mpr (P.root_torus true j m)

theorem borel_le : P.borel ≤ P.U.normalizer := sup_le le_normalizer P.torus_normal

theorem left_parts {x : G} (k : x ∈ P.borel) : ∃ t ∈ P.t.range, ∃ u ∈ P.U, t*u = x := by
  rw [borel,sup_comm] at k
  exact SimplyLaced.sup_factors P.torus_normal k

theorem right_parts {x : G} (k : x ∈ P.borel) : ∃ u ∈ P.U, ∃ t ∈ P.t.range, u*t = x := by
  change x ∈ (↑(P.U ⊔ P.t.range) : Set G) at k
  rw [coe_mul_of_right_le_normalizer_left _ _ P.torus_normal] at k
  exact Set.mem_mul.mp k

end Link

end QIso.Supplement.Octagon
