import Supplement.BinaryStrings.Companion

/-!
# Commuting perpendicular short groups in characteristic two

Transport the vanishing polarization to the simple short
roots and the transverse directions they fix. All transports
are equalities of subgroups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data
variable (T : Data P) (s : Split P) [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]
include s

theorem orthogonal : ⁅T.U V.shortMinus,T.U V.shortPlus⁆ = ⊥ := by
  obtain ⟨r⟩ := T.family s.weights 2
  rw [←T.direction_pos]
  apply eq_bot_iff.mpr
  apply commutator_le.mpr
  rintro _ ⟨x,rfl⟩ y m
  obtain ⟨t,rfl⟩ := r.covers s m
  exact mem_bot.mpr (r.companion_commute s x t).commutator_eq

theorem transport_zero (l : List Node) :
    ⁅T.U (V.act l V.shortMinus),T.U (V.act l V.shortPlus)⁆ = ⊥ := by
  rw [←T.transport _ V.minus_layer.pos.1,←T.transport _ V.plus_layer.pos.1,←StringLaw.conjugate,
    T.orthogonal s,move,Subgroup.smul_bot]

theorem C_first_low : ⁅T.U (V.e C),T.U (ShortPair.left .first)⁆ = ⊥ :=
  T.transport_zero s [B,D,C,B,A]

theorem C_first_high : ⁅T.U (V.e C),T.U (ShortPair.right .first)⁆ = ⊥ :=
  T.transport_zero s [B,D,C,A]

theorem D_last_low : ⁅T.U (V.e D),T.U V.shortMinus⁆ = ⊥ :=
  T.transport_zero s [B,C,B,C,A]

theorem D_last_high : ⁅T.U (V.e D),T.U V.shortPlus⁆ = ⊥ :=
  T.transport_zero s [C,B,C,A]

end Data

end QIso.Supplement.TwoLengths
