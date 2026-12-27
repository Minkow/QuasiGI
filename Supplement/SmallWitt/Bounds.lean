import Supplement.SmallWitt.Origin
import Supplement.SmallWitt.Recognition

/-!
# The four bounds on twelve letters

The automorphism stabilizer of a Sylow subgroup of order eleven
has order dividing 220. Its index is the corresponding Sylow
index in the group, so the outer order divides four.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Twelve
variable (D : Twelve G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]
open Primitive Factors

theorem aut_dvd : Nat.card (MulAut G) ∣ 4 * Nat.card G := by
  let P : Sylow 11 G := Classical.choice inferInstance
  have t := (stabilizer (MulAut G) P).card_mul_index
  rw [sylow_index] at t
  rw [←t,←P.toSubgroup.normalizer.card_mul_index,←mul_assoc,D.n11]
  exact mul_dvd_mul (D.normalizer P) dvd_rfl

theorem conjugation : Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [←MonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro u e
  have a := MonoidHom.mem_ker.mp e
  let P : Sylow 11 G := Classical.choice inferInstance
  obtain ⟨z,n⟩ := D.fixed P
  have l : u ∈ P.toSubgroup.normalizer := by rw [←move_iff,move,a,one_smul]
  have f := mem_stabilizer_iff.mp (n l)
  haveI := D.transitive
  apply mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro x
  obtain ⟨g,rfl⟩ := exists_smul_eq G z x
  have b : u*g*u⁻¹ = g := DFunLike.congr_fun a g
  rw [←mul_smul,mul_inv_eq_iff_eq_mul.mp b,mul_smul,f,one_smul]

theorem out_dvd : Nat.card (Out G) ∣ 4 := out_from_inner D.conjugation D.aut_dvd

theorem outer : IsSolvable (Out G) := soluble_at_four D.out_dvd

theorem automorphisms : Nat.card (MulAut G) ≤ 2^21 := by
  apply (Nat.le_of_dvd (by rw [D.order]; decide) D.aut_dvd).trans
  rw [D.order]; decide

theorem test [Nontrivial G] : Threshold.Test G :=
  small_test D.automorphisms

theorem component [IsSimpleGroup G] (na : Diagonal.Nonabelian G)
    (J : Subgroup (MulAut G)) (h : ContainsInner J)
    (B : Subgroup J) (miss : ¬ (Primitive.inside h).range ≤ B) :
    ComponentCost (Nat.card (J ⧸ B)) (bits J) :=
  small_component D.automorphisms na J h B miss

end Twelve

end QIso.Supplement.Witt
