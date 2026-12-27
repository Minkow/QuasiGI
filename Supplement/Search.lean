import Quasigroup.RebuiltConclusion
import Supplement.Threshold.Primitive
import Supplement.Bases.Reduction
import Supplement.Sections.Cover

/-!
# From finite group inputs to the frozen search specification

The projective law has no external parameters. For the primitive
law the only assumption is the residual automorphism estimate,
which excludes every classical model.
The search also uses an almost simple order bound, from which we
derive the primitive permutation alternative, and the residual
assumptions on generating pairs and outer automorphisms.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
universe v

structure Inputs : Prop where
  permutation : OrderInput.{v}
  pair : PairInput.{v}
  schreier : SchreierInput.{v}
  nonalternating : ∀ p : ℕ, [Fact p.Prime] → AutOrderInput.{v} p

namespace Inputs

theorem of_simple_order (size : OrderInput.{v}) (two : PairInput.{v})
    (out : SchreierInput.{v}) (rest : SimpleOrderInput.{v}) :
    Inputs.{v} := ⟨size,two,out,fun p _ => rest.bound p⟩

/-- A permutation base bound replaces both residual order inputs.
All three arguments concern only nonclassical, nonalternating socles. -/
theorem of_bases (bases : BaseInput.{v}) (two : PairInput.{v})
    (out : SchreierInput.{v}) : Inputs.{v} :=
  of_simple_order bases.order two out (bases.test two)

theorem of_sections (size : OrderInput.{v}) (two : PairInput.{v})
    (out : SchreierInput.{v}) (cover : SectionCover.{v}) : Inputs.{v} :=
  of_simple_order size two out (cover.order two)

theorem of_linear_order (size : OrderInput.{v}) (two : PairInput.{v})
    (out : SchreierInput.{v}) (rest : ∀ p : ℕ, [Fact p.Prime] → LinearOrderInput.{v} p) :
    Inputs.{v} := ⟨size,two,out,fun p _ => (rest p).aut two.full⟩

theorem of_representation (size : OrderInput.{v}) (two : PairInput.{v})
    (out : SchreierInput.{v}) (rest : ∀ p : ℕ, [Fact p.Prime] → RepresentationInput.{v} p) :
    Inputs.{v} := of_linear_order size two out (fun p _ => (rest p).bound)

theorem of_full (size : Factors.PrimitiveSize.{v}) (two : Factors.PairGeneration.{v})
    (out : Factors.Schreier.{v}) (rest : ∀ p : ℕ, [Fact p.Prime] → NonalternatingInput.{v} p) :
    Inputs.{v} :=
  of_representation (OrderInput.of_full size) (PairInput.of_full two) (SchreierInput.of_full out)
    (fun p _ => (rest p).restrict)

theorem representations (h : Inputs.{v}) : Tensor.Problem.ClassicalFacts.{v,v,v} 40 where
  primitive p _ := primitive_of_automorphisms p (h.nonalternating p)
  graphs p _ := projective_law p

theorem laws (h : Inputs.{v}) : KnownBoard.Laws.{v} 40 :=
  ⟨h.representations,h.permutation.full,h.pair.full,h.schreier.full⟩

theorem concrete (h : Inputs.{0}) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n 40 Rebuilt.saving,
      ∀ P Q : Table (Fin n), Rebuilt.Specification h.laws w P Q :=
  Rebuilt.concrete h.laws

end Inputs
end QIso.Supplement
