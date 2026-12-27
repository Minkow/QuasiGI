import Supplement.ShortPairs.Blocks
import Supplement.ShortPairs.Norm
import Supplement.TwoLengths.Parameters

/-!
# The split odd and quadratic actions

Seven scalar pairs, or four scalar and three quadratic
pairs, now follow from the presentation. Neither case
requires extra parameter choices in the input.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open ShortPair Fusion
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]

theorem four : Nat.card LongPair.Index = 4 := by
  unfold LongPair.Index
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]

namespace Data
variable [Finite G] [IsSimpleGroup G] [Finite F]

theorem odd_power {P : Frame F F G} (T : Data P) (s : Split P) (k : (2 : F) ≠ 0) :
    Power G (Nat.card (MulAut G)) := by
  let c := Coefficient.split s
  obtain ⟨r⟩ := T.family c.weights (ringChar F)
  apply T.odd s r.pairs (r.blocks c (ringChar F)) (r.apart_long c (ringChar F))
    r.transitive (by rw [four,ShortPair.card]) k
  intro i x y
  change ⁅Family.low P i x,r.high (fun t => t^2) i y⁆ = _
  rw [r.diagonal c (ringChar F)]
  congr 2
  ring

theorem twisted_power [Finite K] [Algebra F K] {P : Frame F K G} (T : Data P)
    (d : Module.finrank F K = 2) (s : (axes P).Twisted) :
    Power G (Nat.card (MulAut G)) := by
  let c := Coefficient.twisted s
  letI := Gallery.extend_char F K (ringChar F)
  obtain ⟨r⟩ := T.family c.weights (ringChar F)
  apply T.twisted s d r.pairs (r.blocks c (ringChar F)) (r.apart_long c (ringChar F))
    r.transitive (by rw [four,ShortPair.card])
  intro i x y a h
  change ⁅Family.low P i x,r.high (Algebra.norm F) i y⁆ = _
  rw [r.diagonal c (ringChar F),Quadratic.polar d x y a h]

end Data

end QIso.Supplement.TwoLengths
