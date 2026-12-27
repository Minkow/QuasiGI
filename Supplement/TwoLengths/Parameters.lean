import Supplement.TwoLengths.Model
import Supplement.OrbitCost.Prices

/-!
# The remaining local degree calculations

For these comparisons only the indicated commutator
blocks are additional data. Chamber structure, root counts,
and generation are separate consequences of the presentation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace Data
open PairedForms Fusion Multiplicative
variable {F K G : Type v} [Field F] [Field K] [Group G] [Finite F] [Finite G] [IsSimpleGroup G]
  {I : Type u} {J : Type w} [Finite I] {L : Multiplicative F →* G}

theorem primeGround (F : Type v) [Field F] [Finite F] : Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F _⟩

section Ground
variable {P : Frame F F G} (T : Data P) (c : Split P)
include T c

theorem odd [Finite J]
    (A : Pairs I L) (E : Blocks J F L) (b : A.toBlocks.Apart E)
    (r : PairedForms.Transitive L) (l : 7 ≤ Nat.card I + Nat.card J) (k : (2 : F) ≠ 0)
    (h : ∀ i t s, ⁅E.x i t,E.y i s⁆ = L (ofAdd (2*t*s))) :
    Power G (Nat.card (MulAut G)) := by
  letI := primeGround F
  obtain ⟨_,m⟩ := T.split_sizes c
  exact m.odd A E b r l k h

theorem even [CharP F 2] {E : CentralCoordinates.Array J F G}
    (A : Pairs I E.z) (m : E.Moves) (b : E.Abelian)
    (n : E.z (ofAdd 1) ≠ 1) (l : 4 ≤ Nat.card I) (s : 3 ≤ Nat.card J)
    (u : ∀ i t, ∀ z ∈ E.entries, Commute (A.x i t) z)
    (v : ∀ i t, ∀ z ∈ E.entries, Commute (A.y i t) z) :
    Power G (Nat.card (MulAut G)) := by
  letI := primeGround F
  obtain ⟨_,w⟩ := T.split_sizes c
  exact w.even A m b n l s u v

end Ground

theorem twisted [Finite J] [Finite K] [Algebra F K] {P : Frame F K G} (T : Data P)
    (c : (axes P).Twisted) (d : Module.finrank F K = 2)
    (A : Pairs I L) (S : Blocks J K L) (b : A.toBlocks.Apart S)
    (r : PairedForms.Transitive L) (l : 10 ≤ Nat.card I + Nat.card J * 2)
    (h : ∀ i x y a, x*y^Nat.card F + x^Nat.card F*y = algebraMap F K a →
      ⁅S.x i x,S.y i y⁆ = L (ofAdd a)) :
    Power G (Nat.card (MulAut G)) := by
  letI := primeGround F
  obtain ⟨_,m⟩ := T.twisted_sizes d c
  exact m.twisted d A S b r l h

end Data

end QIso.Supplement.TwoLengths
