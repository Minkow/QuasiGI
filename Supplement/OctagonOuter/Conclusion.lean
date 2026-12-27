import Supplement.OctagonOuter.Second
import Supplement.Weyl.Labels

/-!
# The kernel at the linear end

The kernel on the Suzuki group acts faithfully on the two
linear roots. Its first derived subgroup acts by scalars on the
positive root. The opposite action is then determined, giving
derived length at most two for this kernel.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem lower (f : D.action.ker) : f.val.val • P.A.negRoot = P.A.negRoot := by
  rw [←P.left_neg]
  exact D.negative f.val.property true

theorem scalar : derivedSeries D.action.ker 1 ≤
    P.A.scalars.comap (P.both.subtype.comp D.action.ker.subtype) := by
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro f _ g _
  exact P.A.opposed_commutator (D.positive_end f.val.property true) (D.lower f)
    (D.positive_end g.val.property true) (D.lower g)

theorem faithful (f g : D.action.ker)
    (h : ∀ x, f.val.val (P.A.X x) = g.val.val (P.A.X x)) : f = g := by
  let H := MonoidHom.eqLocus f.val.val.toMonoidHom g.val.val.toMonoidHom
  have b : P.B.j.range ≤ H := fun _ m => (D.kernel f m).trans (D.kernel g m).symm
  rw [←P.B.span] at b
  have v : H = ⊤ := by
    apply D.span H
    · intro i
      cases i
      · exact le_sup_left.trans b
      rintro _ ⟨x,rfl⟩
      exact h x
    intro i
    cases i
    · exact le_sup_right.trans b
    rw [P.left_neg]
    rintro _ ⟨x,rfl⟩
    exact P.A.agree (D.lower f) (D.lower g) h x
  exact Subtype.ext (Subtype.ext (MulEquiv.ext fun x => show x ∈ H from v.ge (mem_top x)))

theorem metabelian : derivedSeries D.action.ker 2 = ⊥ := by
  apply eq_bot_iff.mpr
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro f m g n
  apply mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  exact D.faithful (f*g) (g*f) (P.A.scalar_commute (D.scalar m) (D.scalar n))

theorem both_solvable : IsSolvable P.both := by
  letI := small S
  letI : IsSolvable D.action.ker := ⟨2,D.metabelian⟩
  apply solvable_of_ker_le_range D.action.ker.subtype D.action
  rw [Subgroup.range_subtype]

theorem solvable : IsSolvable (Factors.Out G) := by
  letI := D.both_solvable
  exact Opposition.outer D.align

end Link.Intervals

def Covered (G : Type v) [Group G] : Prop :=
  ∃ (F : Type v) (_ : Field F) (_ : CharP F 2) (_ : Finite F)
    (T : Suzuki.Twist F) (L : Link T G), L.Intervals

theorem Covered.pinned (h : Covered G) : Pinned G := by
  obtain ⟨K,_,_,_,T,L,e⟩ := h
  exact ⟨K,inferInstance,inferInstance,inferInstance,T,L,e.toArc.toEnds⟩

theorem Covered.outer [Finite G] (h : Covered G) : IsSolvable (Factors.Out G) := by
  obtain ⟨_,_,_,_,_,_,e⟩ := h
  exact e.solvable

end QIso.Supplement.Octagon
