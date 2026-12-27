import Supplement.MixedPair.Rotation
import Supplement.Amalgam.Edge
import Supplement.Amalgam.Transport
import Supplement.Planes.Edges

/-!
# Two turns on an ordinary edge

Both signed pairs satisfy the rank-two commutator relations.
An image of the two adjacent blocks in a single special linear
group of degree three is sufficient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

open Pin

structure Edge (R T : Axis K G) : Prop where
  left : ∀ b, A2.Test (side R b) (side R (!b)) (side T b)
  right : ∀ b, A2.Test (side T b) (side T (!b)) (side R b)

namespace Edge
variable {R T : Axis K G}

theorem of_pair (p : A2.Pair K (side R) (side T)) : Edge R T :=
  ⟨p.test,p.symm.test⟩

theorem symm (e : Edge R T) : Edge T R := ⟨e.right,e.left⟩

theorem swap (e : Edge R T) (b : Bool) :
    move R.s (side T b) = ⁅side R b,side T b⁆ ∧
    move R.s ⁅side R b,side T b⁆ = side T b := by
  rw [←turn_one]
  exact StringLaw.interchange R _ _ _ (e.left b).same (e.right b).same (e.left b).reverse
    (e.left b).cross

theorem shift (e : Edge R T) (b : Bool) :
    move (R.s * T.s) (side R b) = side T b := by
  rw [move_mul,(e.symm.swap b).1,commutator_comm,(e.swap b).2]

theorem braid [Subsingleton Kˣ] (e : Edge R T) : R.s*T.s*R.s = T.s*R.s*T.s := by
  obtain ⟨a,v⟩ := Pin.transported R T (g := R.s*T.s) (e.shift true) (e.shift false)
  rw [Subsingleton.elim a 1,turn_one,←mul_assoc] at v
  exact v

end Edge

end QIso.Supplement.MixedPair
