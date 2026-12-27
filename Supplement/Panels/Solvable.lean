import Supplement.Panels.Action

/-!
# The kernel on the simple roots has derived length at most two

On each positive root a commutator of label-preserving elements acts
by a scalar. Scalars commute. Agreement on all negative root groups
then follows from the rank-one relations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

namespace Frame.Permutes
variable {P : Frame I K G} {A : Subgroup (MulAut G)} (w : P.Permutes A)
  [∀ i, Finite (K i)]

theorem scalars (i : I) :
    derivedSeries w.action.ker 1 ≤
      (P.axis i).scalars.comap (A.subtype.comp w.action.ker.subtype) := by
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro f _ g _
  exact (P.axis i).opposed_commutator (w.pos_fixed f.property i) (w.neg_fixed f.property i)
    (w.pos_fixed g.property i) (w.neg_fixed g.property i)

theorem metabelian : derivedSeries w.action.ker 2 = ⊥ := by
  apply eq_bot_iff.mpr
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro f m g n
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply Subtype.ext
  apply Subtype.ext
  exact P.determined (w.neg_fixed (f*g).property) (w.neg_fixed (g*f).property)
    (fun i => (P.axis i).scalar_commute (w.scalars i m) (w.scalars i n))

include w in
theorem solvable [Finite I] (d : Diagram.Small P.adjacent) : IsSolvable A :=
  d.solvable w.preserves ⟨2,w.metabelian⟩

end Frame.Permutes

end QIso.Supplement.Panels
