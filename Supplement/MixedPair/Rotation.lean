import Supplement.Fork.Extraction
import Supplement.Gallery.Motion

/-!
# Two end roots on a four-vertex path

A rotation carries one end inwards and its inverse carries
the other end inwards. A power reversing the four simple roots
then gives the opposite root groups. The parameter fields at
the two ends may differ.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

structure Axes (F K G : Type v) [Field F] [Field K] [Group G] where
  A : Axis F G
  B : Axis F G
  C : Axis K G
  D : Axis K G

namespace Axes
variable (S : Axes F K G)

def n := S.A.s * S.B.s * (S.C.s * S.D.s)

structure Rotation : Prop where
  first : move S.n S.A.pos = S.B.pos
  last : move S.n⁻¹ S.D.pos = S.C.pos
  reverse : ∃ m : ℕ, move (S.n^m) S.A.pos = S.A.negRoot ∧
    move (S.n^m) S.B.pos = S.B.negRoot ∧ move (S.n^m) S.C.pos = S.C.negRoot ∧
    move (S.n^m) S.D.pos = S.D.negRoot
  span : ∀ H : Subgroup G, S.A.pos ≤ H → S.A.negRoot ≤ H → S.B.pos ≤ H →
    S.B.negRoot ≤ H → S.C.pos ≤ H → S.C.negRoot ≤ H → S.D.pos ≤ H →
    S.D.negRoot ≤ H → H = ⊤

end Axes

variable {H U : Subgroup G} {g : G}

theorem carry (m : g ∈ H) (a : U ≤ H) : move g U ≤ H :=
  (move_le g a).trans (move_iff.mpr (le_normalizer m)).le

theorem turn {R : Axis F G} (a : R.pos ≤ H) (b : R.negRoot ≤ H) : R.s ∈ H :=
  H.mul_mem (H.mul_mem (a (R.X_mem _)) (b (R.Y_mem _))) (a (R.X_mem _))

theorem nonzero (R : Axis F G) : R.X 1 ≠ 1 :=
  fun e => one_ne_zero (R.inj (e.trans R.zero.symm))

namespace Axes.Rotation
variable {S : Axes F K G} (r : S.Rotation)
include r

theorem full (n : S.n ∈ H) (a : S.A.pos ≤ H) (d : S.D.pos ≤ H) : H = ⊤ := by
  have b : S.B.pos ≤ H := r.first ▸ carry n a
  have c : S.C.pos ≤ H := r.last ▸ carry (H.inv_mem n) d
  obtain ⟨m,p,q,s,t⟩ := r.reverse
  have h := H.pow_mem n m
  exact r.span H a (p ▸ carry h a) b (q ▸ carry h b) c (s ▸ carry h c) d (t ▸ carry h d)

theorem last_turns (n : S.n ∈ H) (a : S.A.pos ≤ H) : S.C.s * S.D.s ∈ H := by
  have b : S.B.pos ≤ H := r.first ▸ carry n a
  obtain ⟨m,p,q,_,_⟩ := r.reverse
  have h := H.pow_mem n m
  have v := turn a (p ▸ carry h a)
  have w := turn b (q ▸ carry h b)
  exact (H.mul_mem_cancel_left (H.mul_mem v w)).mp n

end Axes.Rotation

end QIso.Supplement.MixedPair
