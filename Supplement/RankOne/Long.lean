import Supplement.FixedPair.Field
import Supplement.RankTwo.Coefficients

/-!
# Central translations from a fixed diagonal

Commuting with a fixed diagonal multiplies the parameter by the square of the
diagonal minus one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

theorem long_at [Finite V] [Finite K] (P : Pair O) (r : FixedPair.Enough O.s)
    (m : PolarPair.Admits O d) : HasLong (Recognition.Derived O) O P.u d := by
  obtain ⟨x,z⟩ := FixedPair.square_unit r
  have b := (divU_iff _ _).mp x.property
  let t := (x.val : K)^2 - 1
  have ft : O.s.σ t⁻¹ = t⁻¹ := by unfold t; rw [map_inv₀,map_sub,map_pow,b,map_one]
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  obtain ⟨g,h,l⟩ := (times m ft).realize s
  have j := preserve P x.val b
  have r := l.conj j
  rw [LowPolar.first] at r
  have u := r.scale.slide.difference l.slide s (O.B.zero_right _)
  have e : d*t⁻¹*(x.val : K)*O.s.σ x.val - d*t⁻¹ = d := by
    rw [b,mul_assoc,←sq,←mul_sub_one]
    exact inv_mul_cancel_right₀ (sub_ne_zero.mpr z) d
  rw [e] at u
  exact ⟨_,Subgroup.commutator_mem_commutator j h,u⟩

end QIso.Supplement.RankOne
