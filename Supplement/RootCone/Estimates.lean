import Supplement.RootCone.Long
import Supplement.TwoLengths.Parameters

/-!
# The index and automorphism bounds from the four long pairs

This uses no short-pair relation. The same estimate applies in
characteristic two and for quadratic short-root fields.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Fusion
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include T h p in
theorem five : Line G (Nat.card F ^ 5) := by
  obtain ⟨r⟩ := T.family h p
  exact r.pairs.line r.transitive (s := 4) (by
    unfold LongPair.Index
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool])

section Ground
variable {S : Frame F F G} (D : Data S)
include D in
theorem split_bound (c : Split S) :
    Line G (Nat.card F ^ 5) ∧ Nat.card (MulAut G) ≤ Nat.card F ^ 80 := by
  letI := primeGround F
  obtain ⟨_,m⟩ := D.split_sizes c
  exact ⟨D.five c.weights (ringChar F),m.count⟩
end Ground

include T in
theorem twisted_bound [Algebra F K] (d : Module.finrank F K = 2) (c : (axes P).Twisted) :
    Line G (Nat.card F ^ 5) ∧ Nat.card (MulAut G) ≤ Nat.card F ^ 120 := by
  letI := primeGround F
  letI := Gallery.extend_char F K (ringChar F)
  obtain ⟨_,m⟩ := T.twisted_sizes d c
  exact ⟨T.five (multipliers c) (ringChar F),m.count⟩

end Data

end QIso.Supplement.TwoLengths
