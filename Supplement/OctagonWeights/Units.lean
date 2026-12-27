import Supplement.OvoidPanel.Weights

/-!
# The two exponents of the twisted edge

The maps are on the full multiplicative group. In particular
the weight on the central coordinate is a bijection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F : Type v} [Field F] [CharP F 2] (S : Suzuki.Twist F)

def tau : Fˣ →* Fˣ := Units.map S.σ.toMonoidHom
def rho : Fˣ →* Fˣ := MonoidHom.id _ * tau S
def delta : Fˣ →* Fˣ := MonoidHom.id _ * rho S

theorem tau_val (a : Fˣ) : ↑(tau S a) = S.σ a := rfl
theorem twice (a : Fˣ) : tau S (tau S a) = a^2 := by
  apply Units.ext
  rw [tau_val,tau_val,S.twice,Units.val_pow_eq_pow_val]

theorem rho_eq (a : Fˣ) : rho S a = a * tau S a := rfl
theorem rho_val (a : Fˣ) : ↑(rho S a) = Suzuki.wt S a := rfl
theorem delta_eq (a : Fˣ) : delta S a = a * rho S a := rfl

theorem tau_rho (a : Fˣ) : tau S (rho S a) = delta S a := by
  apply Units.ext
  rw [tau_val,rho_val,Suzuki.wt_twist]
  rfl

theorem rho_tau (a : Fˣ) : rho S (tau S a) = delta S a := by
  rw [←tau_rho,rho_eq,rho_eq,map_mul]

theorem cross_square (a : Fˣ) : crossChar S a ^ 2 = delta S a := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,cross_val,mul_pow]
  have h := S.twice (S.σ.symm a)
  rw [S.σ.apply_symm_apply] at h
  rw [←h,sq,mul_assoc]
  rfl

theorem rho_delta (a : Fˣ) : rho S (delta S a) = delta S a * rho S a ^ 2 := by
  rw [rho_eq,delta_eq,map_mul,tau_rho,delta_eq,rho_eq,sq]
  ac_rfl

theorem rho_onto [Finite F] : Function.Surjective (rho S) := by
  intro a
  obtain ⟨t,h⟩ := Suzuki.wt_onto S (a : F)
  have n : t ≠ 0 := fun z => a.ne_zero (by rw [←h,z,Suzuki.wt_zero])
  exact ⟨Units.mk0 t n,Units.ext h⟩

theorem tau_onto : Function.Surjective (tau S) :=
  fun a => ⟨back S a,Units.ext (S.σ.apply_symm_apply _)⟩

end QIso.Supplement.Octagon
