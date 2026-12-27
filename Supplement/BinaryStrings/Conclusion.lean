import Supplement.BinaryStrings.Moves
import Supplement.ShortPairs.Estimates

/-!
# Degree comparisons for every two-length presentation

The split characteristic-two case uses the commuting
short groups and their conjugate characters. The other
cases use the nondegenerate polarizations.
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
variable [Finite G] [IsSimpleGroup G]

namespace Data
variable [Finite F] {P : Frame F F G} (T : Data P) (s : Split P)
include T s

theorem even_power [CharP F 2] : Power G (Nat.card (MulAut G)) := by
  obtain ⟨r⟩ := T.family s.weights 2
  exact T.even s (E := r.coords s) r.pairs (r.moves s) (r.coordinates_commute s)
    r.transitive.nonzero four.ge ShortPair.card.ge (r.long_x s) (r.long_y s)

theorem split_power : Power G (Nat.card (MulAut G)) := by
  by_cases e : (2 : F) = 0
  · letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using e)
    exact T.even_power s
  exact T.odd_power s e

end Data

theorem Presented.power (h : Presented G) : Power G (Nat.card (MulAut G)) := by
  rcases h with ⟨F,_,_,P,⟨T⟩,c⟩ | ⟨F,K,_,_,_,_,_,P,⟨T⟩,d,c⟩
  · exact T.split_power c
  exact T.twisted_power d c

end QIso.Supplement.TwoLengths
