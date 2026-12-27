import Supplement.BinaryStrings.Transfer
import Supplement.BinaryStrings.Last
import Supplement.BinaryStrings.Target
import Supplement.BinaryStrings.Dilation

/-!
# Every prescribed conjugation on the six parameters

Reindex the one transfer and the two twists. The permutations
are implemented by group elements, and no automorphism of the
ground field is used to change parameters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem moves : (r.coords s).Moves := by
  constructor
  · exact fun a => ⟨(P.axis A).scale a,r.preserves s a,r.scale a⟩
  · intro i j e t
    obtain ⟨σ,g,k,u,v⟩ := r.ordered s e
    rw [←u,←v]
    exact ⟨_,k.transfer (r.transfer s t)⟩
  · intro i t
    obtain ⟨σ,g,k,u⟩ := r.target s i
    obtain ⟨w,q⟩ := r.last_twist s t
    rw [←u]
    exact ⟨_,k.twist q⟩
  intro i
  obtain ⟨σ,g,k,u⟩ := r.target s i
  obtain ⟨w,q⟩ := r.last_twist s 1
  obtain ⟨v,e⟩ := r.last_swap s
  rw [←u]
  exact ⟨_,k.flip.twist (e.reverse q)⟩

end Data.Family

end QIso.Supplement.TwoLengths
