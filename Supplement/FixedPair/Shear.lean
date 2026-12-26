import Supplement.FixedPair.Axis

/-!
# Reading a mixed shear from two diagonal actions

The diagonal on the first position scales the shear by the
given unit. The one on the second scales it by the inverse
unit. We use that both come from the fixed field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}

variable (C) (e : i ≠ j)

theorem left (f : O.s.σ t = (t : K)) (a : K) :
    D C i t * X C e a = X C e ((t : K)*a) * D C i t := by
  have p := (elementary_step C e a).conj (preserve (planePair C i) t f)
  rw [diag_F,if_neg e,one_smul,map_smul,diag_E,if_pos rfl,smul_smul,mul_comm a] at p
  have m := elementary_step C e ((t : K)*a)
  exact mul_inv_eq_iff_eq_mul.mp (LinearEquiv.ext (fun z => (p z).trans (m z).symm))

theorem right (f : O.s.σ t = (t : K)) (a : K) :
    D C j t * X C e a = X C e ((t : K)⁻¹*a) * D C j t := by
  have p := (elementary_step C e a).conj (preserve (planePair C j) t f)
  rw [diag_F,if_pos rfl,map_smul,diag_E,if_neg e.symm,one_smul] at p
  have q := p.scale
  rw [Units.val_inv_eq_inv_val,map_inv₀,f,smul_smul] at q
  have m := elementary_step C e ((t : K)⁻¹*a)
  exact mul_inv_eq_iff_eq_mul.mp (LinearEquiv.ext (fun z => (q z).trans (m z).symm))

include e in
theorem commute (f : O.s.σ t = (t : K)) : Commute (D C i t) (D C j t) := by
  apply same_line (preserve (planePair C j) t f)
  · rw [diag_E,if_neg e.symm,one_smul]
  rw [diag_F,if_neg e.symm,one_smul]

theorem add (a b : K) : X C e a * X C e b = X C e (a+b) := by
  rw [X,X,X,←map_mul,Steinberg.add_move]

theorem neg (a : K) : (X C e a)⁻¹ = X C e (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [add,add_neg_cancel,X,LinearPair.zero,map_one]

theorem divided {a b : K} (p : X C e a * g ∈ H) (q : X C e b * g ∈ H) :
    X C e (a-b) ∈ H := by
  have y := H.mul_mem p (H.inv_mem q)
  rwa [mul_inv_rev,←mul_assoc,mul_inv_cancel_right,neg,add,←sub_eq_add_neg] at y

theorem subtract {a b : K} (p : X C e a ∈ H) (q : X C e b ∈ H) :
    X C e (a-b) ∈ H := by
  have y := H.mul_mem p (H.inv_mem q)
  rwa [neg,add,←sub_eq_add_neg] at y

end QIso.Supplement.FixedPair
