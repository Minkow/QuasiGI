import Supplement.SectionCost
import Supplement.PrimitiveLaw
import Supplement.Normalizer.Index

/-!
# The explicit small-index bound

Apply the fourth-power centralizer result at the original threshold
for recognizing the natural module. The index comparison in this
version uses two-generation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Socle Diagonal Index Clifford
universe u v w
namespace Matrix.Frame
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {P : Subgroup (AddAut V)} (A : Frame P K)

variable [Finite V] [Nontrivial V] [Finite K]

include A in
/-- Retain the threshold used for classifying the natural module. -/
theorem force_section (irr : (motion P.subtype ⊤).Irreducible)
    (prim : (motion P.subtype ⊤).Primitive)
    (big : Nat.card V ^ 40 < Nat.card P) : LargeSection P (Nat.card V) :=
  (A.fourth irr prim ((Nat.pow_le_pow_right Nat.card_pos (by decide : 4 ≤ 40)).trans_lt big)).square

end Matrix.Frame

theorem small_index (p : ℕ) [Fact p.Prime] (two : Factors.PairGeneration.{v})
    (classify : RepresentationInput.{v} p) : SmallIndexBound.{v} p := by
  intro V _ _ _ _ P irr prim big
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame irr prim
  exact LargeSection.cheap P.subtype P.subtype_injective p two classify irr prim big
    (A.force_section irr prim big)

theorem primitive_of_classification (p : ℕ) [Fact p.Prime]
    (two : Factors.PairGeneration.{v})
    (classify : RepresentationInput.{v} p) : Tensor.Problem.NaturalAction.PrimitiveLaw.{u,v,w} p 40 :=
  primitive_of_index p (small_index p two classify) classify

end QIso.Supplement
