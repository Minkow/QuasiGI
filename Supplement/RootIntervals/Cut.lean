import Supplement.RootIntervals.Interior

/-!
# The two endpoints normalize the intervening band

A decomposition through the first factor will be used for
successive projections, without any ambient normality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite G]

theorem low {a b : ℕ} (r : b ≤ 8) :
    P.root true a ≤ (P.band true (a+1) b).normalizer := by
  intro x m
  have e : P.band true (a+1) b ≤
      (P.band true (a+1) b).comap (MulAut.conj x).toMonoidHom := by
    apply P.band_le
    intro j l h y n
    have v := commutator_le.mp (D.inside true l (h.trans_le r)) _ m _ n
    have f := mul_mem (P.subband le_rfl h.le v) (P.in_band l h n)
    rw [commutatorElement_def,inv_mul_cancel_right] at f
    exact f
  exact mem_normalizer_fintype fun _ h => e h

theorem high {a b : ℕ} (r : b < 8) :
    P.root true b ≤ (P.band true a b).normalizer := by
  intro x m
  have e : P.band true a b ≤ (P.band true a b).comap (MulAut.conj x).toMonoidHom := by
    apply P.band_le
    intro j l h y n
    have v := inv_mem (commutator_le.mp (D.inside true h r) _ n _ m)
    rw [commutatorElement_inv] at v
    have f := mul_mem (P.subband (l.trans (Nat.le_succ _)) le_rfl v)
      (P.in_band l h n)
    rw [commutatorElement_def,inv_mul_cancel_right] at f
    exact f
  exact mem_normalizer_fintype fun _ h => e h

theorem cut {a b : ℕ} (l : a < b) (r : b ≤ 8)
    {x : G} (h : x ∈ P.band true a b) :
    ∃ y ∈ P.root true a, ∃ n ∈ P.band true (a+1) b, y*n = x := by
  rw [P.band_step l] at h
  exact SimplyLaced.sup_factors (D.low r) h

end Link.Intervals

end QIso.Supplement.Octagon
