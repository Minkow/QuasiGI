import Supplement.Unital.Order
import Supplement.Unital.SmallOrder

/-!
# Two generators in the three-dimensional twisted case

The smallest matrix field gives a solvable derived group.
Over every larger field the fixed field has a second nonzero
scalar, enough for the torus argument.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Module Submodule Subgroup Isometry PolarPair SmallRank
open Polar hiding step
open Recognition Trim LowPolar Hyperbolic FullDegree
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type v} [Group T]

namespace Frame
variable (A : Frame O) [Finite K] [Finite V]

include A

omit [Finite V] in
theorem square : Nat.card K = width O ^ 2 := FiveDegree.width_square A.pair A.twist

omit [Finite V] in
theorem minimum : 2 ≤ width O := by
  have n := RankOne.enough_scalars A.twist
  rw [A.square] at n
  by_contra! e
  have t := Nat.pow_le_pow_left (show width O ≤ 1 by omega) 2
  omega

theorem tiny (w : width O = 2) : IsSolvable (Recognition.Derived O) := by
  letI := Implementer.finiteLinear K V
  apply order_216
  rw [A.order,A.square,w]
  decide

omit [Finite V] in
theorem units (w : 3 ≤ width O) : 1 < Nat.card (fixedUnits O.s) := by
  have a : 9 ≤ Nat.card K := by rw [A.square]; exact Nat.pow_le_pow_left w 2
  have b := field_square O.s
  by_contra! h
  have := Nat.pow_le_pow_left (by omega : Nat.card (fixedUnits O.s) + 1 ≤ 2) 2
  omega

variable [IsSimpleGroup T]

theorem large (e : T ≃* Projectivization (fullGroup O)) (na : Diagonal.Nonabelian T) :
    3 ≤ width O := by
  have m := A.minimum
  by_contra! b
  exact RankOne.derived_nonsolvable e na (A.tiny (by omega))

theorem generators (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases n : Diagonal.Nonabelian T
  · exact FixedPair.pair_of_two (RankOne.three A.dim A.twist (A.units (A.large e n)) e)
  unfold Diagonal.Nonabelian at n
  push_neg at n
  obtain ⟨x,h⟩ := exists_ne (1 : T)
  let B := Subgroup.closure {x,(1 : T)}
  have j : B.Normal := ⟨fun a m g => by rw [n g a,mul_inv_cancel_right]; exact m⟩
  refine ⟨x,1,(IsSimpleGroup.eq_bot_or_eq_top_of_normal B j).resolve_left ?_⟩
  intro r
  have m : x ∈ B := Subgroup.subset_closure (by simp)
  exact h (Subgroup.mem_bot.mp (r ▸ m))

end Frame
end QIso.Supplement.Unital
