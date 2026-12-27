import Supplement.EightRoots.Primary

/-!
# Deleting a simple root from an intersection

The opposite two-subgroup need not normalize the other
seven roots. Intersect it with their normalizer before adjoining
them. This is what permits the separation argument in the
rank-one subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

theorem trim (i : Bool) {W : Subgroup G} (s : IsPGroup 2 W) (t : P.neg i ≤ W) :
    P.U ⊓ W ≤ P.rest i := by
  let M := W ⊓ (P.rest i).normalizer
  let N := M ⊔ P.rest i
  have m : IsPGroup 2 M := s.to_inf_left
  have b : IsPGroup 2 N :=
    m.to_sup_of_normal_right' (D.primary.to_le (D.rest_le i)) inf_le_right
  have d := P.separate_pos i b ((le_inf t (D.negative_normal i)).trans le_sup_left)
  rintro x ⟨u,h⟩
  obtain ⟨a,p,y,k,rfl⟩ := D.remove i u
  have e : a*y ∈ M :=
    ⟨h,mul_mem (D.normal i le_rfl p) (le_normalizer k)⟩
  have f : a ∈ N :=
    (N.mul_mem_cancel_right (show y ∈ N from mem_sup_right k)).mp (mem_sup_left e)
  have z : a ∈ P.pos i ⊓ N := ⟨p,f⟩
  rw [d,mem_bot] at z
  rwa [z,one_mul]

theorem disjoint_end (i : Bool) : P.pos i ⊓ P.rest i = ⊥ := by
  have h := D.primary.map (MulAut.conj (P.turn i)).toMonoidHom
  have t : P.neg i ≤ move (P.turn i) P.U := move_le _ (D.pos_le i)
  apply eq_bot_iff.mpr
  have k : P.rest i ≤ move (P.turn i) P.U :=
    (move_iff.mpr (D.stable i)).ge.trans (move_le _ (D.rest_le i))
  exact (inf_le_inf_left _ k).trans_eq (P.separate_pos i h t)

end Link.Intervals

end QIso.Supplement.Octagon
