import Supplement.WittDegree.Gap
import Supplement.Primitive.Budget

/-!
# Paying for the two possible ranges of degrees

The logarithmic cost is at most 29. Degrees below 25
use the two-copy inequality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon Primitive Factors
universe u v w

variable {J : Type v} [Group J] [Finite J]

theorem cost (Y : Type w) [MulAction J Y] [Finite Y]
    [IsPretransitive J Y] [FaithfulSMul J Y]
    (b : 23 ∣ Nat.card J) (d : Nat.card J ∣ 2*244823040)
    (m : ∀ H : Subgroup J, Nat.card H = 23 → Nat.card H.normalizer ∣ 506) :
    ComponentCost (Nat.card Y) (bits J) := by
  obtain ⟨u,v⟩ := gap Y b d m
  have e : bits J ≤ 29 := by
    have t := monotone Nat.card_pos ((Nat.le_of_dvd (by decide) d).trans
      (by decide : 2*244823040 ≤ 2^29))
    rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at t
    norm_num at t
    exact t
  constructor
  · intro h
    have a := floor_bits (k := 5) (n := Nat.card Y) (v h)
    norm_num at a
    unfold budget
    nlinarith [sq_nonneg (lg (Nat.card Y)-5)]
  intro _
  have a := floor_bits (k := 4) (n := Nat.card Y) (by omega)
  norm_num at a
  rw [budget,lg_pow,Nat.cast_ofNat]
  nlinarith [sq_nonneg (lg (Nat.card Y)-4)]

end QIso.Supplement.Witt
