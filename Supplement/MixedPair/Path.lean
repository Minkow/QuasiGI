import Supplement.MixedPair.Small
import Supplement.MixedPair.Large

/-!
# Reducing the rotation to the two outer edges

Away from an edge both signs commute. For the two ordinary
edges only the signed commutators are required. The edge with
unequal lengths need not satisfy an ordinary braid relation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

open Pin

def Remote (R : Axis F G) (T : Axis K G) : Prop :=
  ∀ b c, ⁅side R b,side T c⁆ = ⊥

namespace Remote
variable {R : Axis F G} {T : Axis K G} (h : Remote R T)
include h

theorem symm : Remote T R := by
  intro b c
  rw [commutator_comm,h c b]

theorem fixed : move R.s T.pos = T.pos := by
  rw [←turn_one]
  exact turn_normalizes R 1 true (StringLaw.normalizes ((h true true).le.trans bot_le))
    (StringLaw.normalizes ((h false true).le.trans bot_le))

theorem commute : Commute (R.X 1) (T.X 1 * T.s) := by
  have p := StringLaw.quiet (h true true) (R.X_mem 1) (T.X_mem 1)
  have q := StringLaw.quiet (h true false) (R.X_mem 1) (T.Y_mem (-1))
  exact p.mul_right ((p.mul_right q).mul_right p)

end Remote

namespace Axes
variable (S : Axes F K G)

structure Path : Prop where
  ab : Edge S.A S.B
  cd : Edge S.C S.D
  ac : Remote S.A S.C
  ad : Remote S.A S.D
  bd : Remote S.B S.D
  reverse : ∃ m : ℕ, move (S.n^m) S.A.pos = S.A.negRoot ∧
    move (S.n^m) S.B.pos = S.B.negRoot ∧ move (S.n^m) S.C.pos = S.C.negRoot ∧
    move (S.n^m) S.D.pos = S.D.negRoot
  span : ∀ H : Subgroup G, S.A.pos ≤ H → S.A.negRoot ≤ H → S.B.pos ≤ H →
    S.B.negRoot ≤ H → S.C.pos ≤ H → S.C.negRoot ≤ H → S.D.pos ≤ H →
    S.D.negRoot ≤ H → H = ⊤

variable {S}

theorem Path.rotation (p : S.Path) : S.Rotation := by
  refine ⟨?_,?_,p.reverse,p.span⟩
  · rw [n,move_mul,move_mul S.C.s S.D.s,p.ad.symm.fixed,p.ac.symm.fixed]
    exact p.ab.shift true
  have h : move S.n S.C.pos = S.D.pos := by
    have e : move (S.C.s * S.D.s) S.C.pos = S.D.pos := p.cd.shift true
    rw [n,move_mul,e,move_mul,p.bd.fixed,p.ad.fixed]
  rw [←h,move_inv]

theorem Path.pair_binary [Subsingleton Fˣ] [Subsingleton Kˣ] (p : S.Path) :
    ∃ x y : G, closure {x,y} = ⊤ :=
  p.rotation.binary p.cd p.ad.commute

end Axes

end QIso.Supplement.MixedPair
