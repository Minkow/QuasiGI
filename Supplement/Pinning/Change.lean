import Supplement.Pinning.Coherence
import Supplement.Pinning.Relabel

/-!
# Reparametrization preserves the labelled root subgroups
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

open Pin
variable (η : I → K ≃+* K)

def newFrame : Panels.Frame I (fun _ => K) G where
  axis i := relabel (D.R i) (η i)
  cross := by
    intro i j n t u
    rw [relabel_X,relabel_Y]
    exact D.frame.cross i j n _ _
  span := by
    intro H x y
    apply D.frame.span H
    · intro i
      exact (relabel_pos (D.R i) (η i)).ge.trans (x i)
    intro i
    exact (relabel_neg (D.R i) (η i)).ge.trans (y i)

def repin : LocalData P K G where
  obtuse := D.obtuse
  frame := D.newFrame η
  A := D.A
  pos i := (D.pos i).trans (relabel_pos _ _).symm
  neg i := (D.neg i).trans (relabel_neg _ _).symm
  motion := by
    intro i x r
    change move (relabel (D.R i) (η i)).s _ = _
    rw [relabel_s,D.motion _ _ r]
  upper := D.upper
  commute := D.commute

theorem same (i : I) : (D.repin η).R i = relabel (D.R i) (η i) := rfl

theorem same_root (x : Vector I) : (D.repin η).A x = D.A x := rfl

end LocalData

end QIso.Supplement.SimplyLaced
