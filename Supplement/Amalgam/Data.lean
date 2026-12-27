import Supplement.Amalgam.Sides
import Supplement.Lattice.Leaves
import Supplement.Panels.Frame

/-!
# Rank-two data for a simply laced diagram

Only the simple rank-one embeddings are supplied. For each edge
and either sign the double commutator in the same direction
vanishes and the opposite one recovers the other endpoint.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin

structure RankTwo (P : Form I) (K G : Type v) [Field K] [Group G] where
  obtuse : P.Obtuse
  F : Panels.Frame I (fun _ => K) G
  remote : ∀ i j, P.B (simple i) (simple j) = 0 → ∀ b,
    ⁅side (F.axis i) b,side (F.axis j) b⁆ = ⊥
  same : ∀ i j, P.Edge i j → ∀ b,
    ⁅side (F.axis i) b,⁅side (F.axis i) b,side (F.axis j) b⁆⁆ = ⊥
  reverse : ∀ i j, P.Edge i j → ∀ b,
    ⁅side (F.axis i) (!b),⁅side (F.axis i) b,side (F.axis j) b⁆⁆ = side (F.axis j) b

namespace RankTwo
variable (D : RankTwo P K G)

abbrev R (i : I) := D.F.axis i
abbrev U (i : I) (b : Bool) := side (D.R i) b
abbrev s (i : I) := (D.R i).s

theorem cross {i j : I} (h : i ≠ j) (b : Bool) : ⁅D.U i (!b),D.U j b⁆ = ⊥ := by
  rw [eq_bot_iff,commutator_le]
  cases b
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (D.F.cross i j h x y))
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (D.F.cross j i h.symm y x).symm)

end RankTwo

end QIso.Supplement.SimplyLaced
