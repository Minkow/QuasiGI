import Supplement.RootProjection.Diagonal
import Supplement.RootProjection.Eliminate

/-!
# Removing a leading coordinate from a band

The subgroup on the right may be a proper central line in the
last root group. Similarly, a previous squaring step can leave
only a subline of the first root group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

theorem discard {j k : ℕ} (l : j < k) (r : k < 8) {L V : Line F G}
    (a : L.pos ≤ P.R j) (b : V.pos ≤ P.R k) {σ : F ≃+* F} {x : G}
    (m : Mismatch S σ x V L (P.band true (j+1) k))
    (h : ∀ t, ∃ u, Leading (P.band true (j+1) k) (L.X u) ⁅x,V.X t⁆) (t : F) :
    ⁅x,V.X t⁆ ∈ P.band true (j+1) k := by
  refine eliminate m ?_ (a.trans (D.low r.le)) (b.trans (D.high r)) ?_ h t
  · exact eq_bot_iff.mpr ((inf_le_inf_right _ a).trans_eq (D.apart true l r.le))
  rw [commutator_comm]
  exact (commutator_mono a b).trans (D.inside true l r)

theorem discard_full {j k : ℕ} (l : j < k) (r : k < 8) {L V : Line F G}
    (a : L.pos = P.R j) (b : V.pos ≤ P.R k) {σ : F ≃+* F} {x : G}
    (m : Mismatch S σ x V L (P.band true (j+1) k))
    (h : ∀ t, ⁅x,V.X t⁆ ∈ P.band true j k) (t : F) :
    ⁅x,V.X t⁆ ∈ P.band true (j+1) k := by
  apply D.discard l r a.le b m _ t
  intro u
  obtain ⟨y,s,w⟩ := D.cut l r.le (h u)
  obtain ⟨p,rfl⟩ := L.member (a.ge s)
  exact ⟨p,w⟩

omit [Finite F] in
theorem doubled {j k : ℕ} (l : j < k) (r : k < 8)
    {x y : G} (b : y ∈ P.R k) (z : ⁅x,y⁆ ∈ P.band true j k) :
    ∃ v ∈ P.R j, Leading (P.band true (j+1) k) (v*v) ⁅x,y*y⁆ := by
  obtain ⟨v,c,h⟩ := D.cut l r.le z
  refine ⟨v,c,Leading.square (D.high r b) (D.low r.le c) ?_ h⟩
  rw [←commutatorElement_inv]
  exact inv_mem (commutator_le.mp (D.inside true l r) _ c _ b)

end Link.Intervals

end QIso.Supplement.Octagon
