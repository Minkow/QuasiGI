import Supplement.RankTwo.Isometries

/-!
# Projective linear representatives in the unitary four-space

The scalar multiples of each representative number r squared
minus one, but only r minus one similitude multipliers are possible.
Their ratio cancels the last factor r plus one in the order bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree Hyperbolic Index
variable [Finite V] [Finite K]

theorem remove_scalars {r q a : ℕ} (p : 2 < q) (w : q = r^2)
    (h : (q-1)*a ≤ (r-1)*((r+1)*r^15)) : a ≤ r^15 := by
  have e : (r-1)*(r+1) = q-1 := by
    rw [Nat.sub_mul,one_mul,mul_add r,mul_one,←sq,←w]
    omega
  rw [←mul_assoc,e] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem matrices (P : Pair O) (d : finrank K V = 4) (q : 2 < Nat.card K)
    (t : Twisted O.s) : Nat.card (Index.Matrices (Recognition.Derived O)) ≤ width O^15 := by
  have h := fixed_multipliers O (.inr ⟨d,.inl t,q⟩)
  rw [Nat.card_units] at h
  have e := FiveDegree.width_square P t
  have a := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (((FiveDegree.fixed_square O.s t).symm.trans e).le)
  have m := (FiveDegree.fixed_units O.s).trans (Nat.sub_le_sub_right a 1)
  exact remove_scalars q e (h.trans (Nat.mul_le_mul m (isometries P d q t)))

end QIso.Supplement.RankTwo
