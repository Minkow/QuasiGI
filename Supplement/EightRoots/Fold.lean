import Supplement.EightRoots.Borel
import Supplement.EightRoots.Collect

/-!
# Moving an endpoint across an element of the Borel subgroup

The diagonal first moves through the turn. Removing the last
translation leaves an element transported into the positive
subgroup. The return crossing uses a rank-one factorization.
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

theorem isolate (i : Bool) {b : G} (m : b ∈ P.borel) :
    ∃ a ∈ P.borel, ∃ r ∈ P.pos i, P.turn i * b = a * P.turn i * r := by
  obtain ⟨t,h,x,p,rfl⟩ := P.left_parts m
  obtain ⟨v,k,r,u,rfl⟩ := D.split_off i p
  have q := (mem_normalizer_iff.mp (P.turn_normal i) t).mp h
  have y := D.rest_le i ((mem_normalizer_iff.mp (D.stable i) v).mp k)
  refine ⟨_,mul_mem (P.T_le q) (P.U_le y),r,u,?_⟩
  simp only [←mul_assoc,inv_mul_cancel_right]

theorem opposite_fold (i : Bool) {b : G} (m : b ∈ P.borel) :
    ∃ r ∈ P.pos i, ∃ c ∈ P.borel, b * P.turn i = r * P.turn i * c := by
  obtain ⟨c,h,r,u,t⟩ := D.isolate i (P.borel.inv_mem m)
  refine ⟨_,(P.pos i).inv_mem u,_,P.borel.inv_mem h,?_⟩
  simpa only [mul_inv_rev,inv_inv,P.turn_inv,←mul_assoc] using congrArg Inv.inv t

omit [Finite G] in
theorem peel (i : Bool) {x : G} (h : x ∈ P.pos i) (n : x ≠ 1) :
    ∃ b ∈ P.borel, ∃ y ∈ P.neg i, P.turn i * x = b*y := by
  have u : P.pos i ≤ P.borel := (D.pos_le i).trans P.U_le
  cases i
  · obtain ⟨v,t,a,y,k,e⟩ := P.B.gauss h n
    exact ⟨_,mul_mem (u t) (P.T_le (P.second_mem a)),y,k,e⟩
  obtain ⟨t,rfl⟩ := h
  have v : t ≠ 0 := by rintro rfl; exact n P.A.zero
  rw [P.left_neg]
  exact ⟨_,mul_mem (u (P.A.X_mem _)) (P.T_le (P.first_mem _)),_,P.A.Y_mem _,P.A.gauss t v⟩

end Link.Intervals

end QIso.Supplement.Octagon
