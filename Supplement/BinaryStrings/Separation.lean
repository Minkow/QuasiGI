import Supplement.ShortPairs.RankTwo

/-!
# Separating opposite sides of a string

A single integral functional puts the two end groups on
one side of the wall and the middle group on the other.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem cut {x y z : V} (a : x.pos) (b : y.pos) (c : z.pos) (f : V)
    (i : 0 < f.eval x) (j : 0 < f.eval y) (k : f.eval z < 0) :
    T.U z ⊓ (T.U x ⊔ T.U y) = ⊥ := by
  obtain ⟨l,w⟩ := T.orient h f
  let g := RootSystem.word P l
  have r : T.U x ⊔ T.U y ≤ move g⁻¹ (T.chart h).U :=
    sup_le (RootSystem.Chart.pull_le.mpr (w _ (Or.inl a) i))
      (RootSystem.Chart.pull_le.mpr (w _ (Or.inl b) j))
  have t : T.U z ≤ move g⁻¹ (T.opposite h) :=
    RootSystem.Chart.pull_le.mpr (T.forward h p l (x := ⟨_,c⟩)
      (w (-z) (V.Signed.negative (Or.inl c)) (by rw [V.eval_neg]; omega)))
  rw [inf_comm]
  apply eq_bot_iff.mpr
  apply (inf_le_inf r t).trans
  unfold move
  rw [←aut_inf,T.disjoint h p,Subgroup.smul_bot]

theorem short_cut :
    T.U V.shortPlus ⊓ (T.U V.shortMinus ⊔ T.center) = ⊥ :=
  T.cut h p V.minus_layer.pos V.highest_pos V.plus_layer.pos (V.measure 1 0 0 (-2))
    (by decide) (by decide) (by decide)

end Data

end QIso.Supplement.TwoLengths
