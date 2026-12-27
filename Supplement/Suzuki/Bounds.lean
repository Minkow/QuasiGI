import Supplement.Suzuki.Fixed
import Supplement.Suzuki.Simple
import Supplement.Index.Column
import Mathlib.Tactic.Linarith

/-!
# Outer automorphisms and permutation degree

Every nonidentity central root element is conjugate to every
other one. Their common support has size divisible by the order
of this additive group in any permutation action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

variable [Finite K]

theorem solvable : IsSolvable (Factors.Out (group S)) := by
  letI := simple S
  exact (action S).solvable orders (rigid S)

theorem bound : Nat.card (MulAut (group S)) ≤ Nat.card K ^ 6 := by
  letI := simple S
  apply ((action S).automorphisms orders (rigid S)).trans
  rw [Nat.card_prod,Nat.card_units,←sq (Nat.card K-1),←mul_pow,show 6 = 3*2 from rfl,pow_mul]
  apply Nat.pow_le_pow_left
  have e := Nat.sub_add_cancel (Nat.card_pos (α := K))
  have m := S.size
  nlinarith [congrArg (fun n => (1 + Nat.card K*Nat.card K)*n) e]

universe w
variable {X : Type w} (ρ : group S →* Perm X)

def centralAction : AddAction K X where
  vadd y x := ρ (S.chart.U (0,y)) x
  zero_vadd x := by
    change ρ (S.chart.U 0) x = x
    rw [U_zero,map_one]; rfl
  add_vadd y z x := by
    change ρ (S.chart.U (0,y+z)) x = ρ (S.chart.U (0,y)) (ρ (S.chart.U (0,z)) x)
    rw [←mul_apply,←map_mul,U_mul]
    simp [shift]

theorem degree [Finite X] (i : Function.Injective ρ) : Nat.card K ≤ Nat.card X := by
  letI := centralAction S ρ
  have h : ∃ x : X, (1 : K) +ᵥ x ≠ x := by
    by_contra! f
    have d : ρ (S.chart.U (0,1)) = 1 := Equiv.ext f
    have e := S.chart.U_injective (i (d.trans (by rw [U_zero,map_one] : 1 = ρ (S.chart.U 0))))
    exact one_ne_zero (congrArg Prod.snd e)
  obtain ⟨x,m⟩ := h
  apply Index.Linear.support_bound m
  intro y n
  obtain ⟨b,u⟩ := wt_onto S y
  let a := Units.mk0 b (fun h => n (u.symm.trans (by rw [h,wt_zero])))
  refine ⟨ρ (S.chart.D a),fun z => ?_⟩
  have j := S.chart.D_move a (0,1)
  have l : S.chart.D a * S.chart.U (0,1) = S.chart.U (0,y) * S.chart.D a := by
    rw [←mul_inv_eq_iff_eq_mul,j]
    simp [stretch,a,u]
  change ρ (S.chart.D a) (ρ (S.chart.U (0,1)) z) = ρ (S.chart.U (0,y)) (ρ (S.chart.D a) z)
  rw [←mul_apply,←mul_apply,←map_mul,←map_mul,l]

end QIso.Supplement.Suzuki
