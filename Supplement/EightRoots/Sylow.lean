import Supplement.EightRoots.Positions
import Supplement.Chamber.Pair

/-!
# A Sylow subgroup and its opposite

The normalizer calculation and coprimality of the torus
order give the Sylow property. Each outer class consequently
has a representative preserving both chosen signs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

def Link.both (P : Link S G) := Opposition.orderedPair P.U P.V

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem borel_size : Nat.card P.borel = Nat.card P.U * Nat.card P.t.range := by
  apply Gallery.product_card P.U_le P.T_le _ (fun _ => P.right_parts)
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp D.primary
  intro x m t
  have a : orderOf x ∣ Nat.card P.U :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,m⟩ : P.U))))
  have b : orderOf x ∣ Nat.card P.t.range :=
    orderOf_dvd_iff_pow_eq_one.mpr
      (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,t⟩ : P.t.range))))
  rw [e] at a
  exact orderOf_eq_one_iff.mp (((P.odd.pow_left n).of_dvd_left a).eq_one_of_dvd b)

theorem prime_index : ¬ 2 ∣ P.U.index := by
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp D.primary
  intro h
  have b : 2^(n+1) ∣ Nat.card G := by
    rw [←P.U.index_mul_card,e,pow_succ']
    exact mul_dvd_mul h dvd_rfl
  have k := Sylow.prime_pow_dvd_card_normalizer b e
  rw [D.normalizer,D.borel_size,e,pow_succ,
    Nat.mul_dvd_mul_iff_left (pow_pos Nat.prime_two.pos n)] at k
  exact Nat.prime_two.coprime_iff_not_dvd.mp P.odd k

def sylow : Sylow 2 G := D.primary.toSylow D.prime_index

theorem polar : P.V ⊓ P.borel = ⊥ := by
  rw [←D.normalizer]
  exact (D.opposite_power.inf_normalizer_sylow D.sylow).trans
    ((inf_comm P.V P.U).trans D.disjoint)

theorem align (a : MulAut G) : ∃ g : G, MulAut.conj g * a ∈ P.both :=
  Opposition.align D.sylow P.long D.disjoint (fun _ => D.position) a

end Link.Intervals

end QIso.Supplement.Octagon
