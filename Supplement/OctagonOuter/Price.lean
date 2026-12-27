import Supplement.OctagonOuter.Conclusion
import Supplement.EightRoots.Order
import Supplement.Panels.Factors

/-!
# Counting aligned automorphisms

For the second end count a cyclic diagonal and its pointwise
stabilizer. For the first, a scalar and a field automorphism
suffice. Dividing the chamber count by the torus order before
multiplying these bounds saves a factor of the field order squared.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

theorem second_count [Finite F] (T : Suzuki.Twist F) :
    Nat.card (Stabilizer T) ≤ Nat.card F^2 := by
  letI := Suzuki.simple T
  letI := (Suzuki.action T).diagonal_cyclic Suzuki.orders
  unfold Stabilizer
  apply Unital.count_fix.trans
  rw [(Suzuki.action T).diagonal_order Suzuki.orders,sq]
  have u : Nat.card Fˣ ≤ Nat.card F := by rw [Nat.card_units]; exact Nat.sub_le _ _
  exact Nat.mul_le_mul u (((Suzuki.action T).count Suzuki.orders (Suzuki.rigid T)).trans u)

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem linear_count : Nat.card D.action.ker ≤ Nat.card F^2 := by
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  choose u σ e using fun f : D.action.ker =>
    P.A.opposed 2 (D.positive_end f.val.property true) (D.lower f)
  let z (f : D.action.ker) := (u f,σ f)
  have i : Function.Injective z := by
    intro f g h
    have a : u f = u g := congrArg Prod.fst h
    have b : σ f = σ g := congrArg Prod.snd h
    exact D.faithful f g (fun x => by rw [e,e,a,b])
  have m := Nat.card_le_card_of_injective z i
  rw [Nat.card_prod,Nat.card_units,IsGalois.card_aut_eq_finrank] at m
  have r := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card] at r
  have k := Panels.field_factor r.ge
  omega

theorem both_count : Nat.card P.both ≤ Nat.card F^4 := by
  rw [←D.action.ker.index_mul_card,Subgroup.index_ker]
  exact (Nat.mul_le_mul (D.action.range.card_le_card_group.trans (second_count S))
    D.linear_count).trans_eq (by rw [←pow_add])

theorem automorphisms : Nat.card (MulAut G) ≤ Nat.card F^30 := by
  have m : P.both.index ≤ P.t.range.index := Opposition.index D.align (fun h => P.orbit _ h)
  rw [←P.both.index_mul_card]
  exact (Nat.mul_le_mul (m.trans D.torus_index) D.both_count).trans_eq (by rw [←pow_add])

end Link.Intervals

end QIso.Supplement.Octagon
