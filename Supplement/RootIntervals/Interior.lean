import Supplement.RootIntervals.Band

/-!
# Commutators and separation on a subinterval

No uniqueness of an ordered decomposition is assumed. At each
cut the deleted simple group is disjoint from the entire tail
by the two-subgroup argument.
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

theorem inside (i : Bool) {a b : ℕ} (l : a < b) (r : b < 8) :
    ⁅P.root i a,P.root i b⁆ ≤ P.band i (a+1) b := by
  induction a generalizing i b with
  | zero =>
    obtain _|j := b
    · omega
    exact (D.between i j (by omega)).trans (P.interior_le (fun k h =>
      P.in_band (by omega) (by omega)))
  | succ a ih =>
    obtain _|b := b
    · omega
    rw [P.next,P.next,P.peel]
    apply commutator_le.mpr
    rintro _ ⟨x,u,rfl⟩ _ ⟨y,v,rfl⟩
    change ⁅MulAut.conj _ x,MulAut.conj _ y⁆ ∈ _
    rw [←map_commutatorElement]
    exact move_intro _ (commutator_le.mp
      (ih (!i) (b := b) (by omega) (by omega)) x u y v)

theorem apart [Finite F] [Finite G] (i : Bool) {a b : ℕ} (l : a < b) (r : b ≤ 8) :
    P.root i a ⊓ P.band i (a+1) b = ⊥ := by
  induction a generalizing i b with
  | zero =>
    have h : P.band i 1 b ≤ P.rest i := by
      apply P.band_le
      rintro (_|j) h k
      · omega
      exact P.in_interior (by omega)
    exact eq_bot_iff.mpr ((inf_le_inf_left _ h).trans_eq (D.disjoint_end i))
  | succ a ih =>
    obtain _|b := b
    · omega
    rw [P.next,P.peel,move,move,←aut_inf,ih (!i) (b := b) (by omega) (by omega)]
    simp

theorem adjacent {i : Bool} {a : ℕ} (h : a+1 < 8)
    {x y : G} (m : x ∈ P.root i a) (n : y ∈ P.root i (a+1)) : Commute x y := by
  have e := commutator_le.mp (D.inside i (Nat.lt_succ_self a) h) _ m _ n
  rw [P.band_empty,mem_bot] at e
  exact commutatorElement_eq_one_iff_commute.mp e

end Link.Intervals

end QIso.Supplement.Octagon
