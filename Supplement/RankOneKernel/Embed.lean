import Supplement.RankOneKernel.Connected

/-!
# Building the generating family of embedded axes
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin AxisMap

theorem AxisMap.on_axis (R : Axis K G) (b : Bool) : U R.j b = side R b := by
  cases b
  · apply le_antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact R.Y_mem t
    rintro _ ⟨t,rfl⟩
    exact ⟨_,(std K).Y_mem t,rfl⟩
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact R.X_mem t
  rintro _ ⟨t,rfl⟩
  exact ⟨_,(std K).X_mem t,rfl⟩

namespace SimpleMaps
variable [Fintype I] [Nontrivial G] (D : SimpleMaps P K G) (S : Shape P)

def axis (i : I) : Axis K G := ⟨D.j i,D.faithful S i⟩

theorem face (i : I) (b : Bool) : side (D.axis S i) b = U (D.j i) b :=
  (on_axis _ _).symm

def frame : Panels.Frame I (fun _ => K) G where
  axis := D.axis S
  cross := fun i j d a b =>
    (StringLaw.quiet (D.cross j i d.symm) (y_mem _ b) (x_mem _ a)).symm
  span := by
    intro H h k
    exact D.span H (fun i => (D.face S i true).ge.trans (h i))
      (fun i => (D.face S i false).ge.trans (k i))

def embed : RankTwo P K G where
  obtuse := D.obtuse
  F := D.frame S
  remote := by
    intro i j k b
    simp only [frame,D.face]
    exact D.remote i j k b
  same := by
    intro i j k b
    simp only [frame,D.face]
    exact D.same i j k b
  reverse := by
    intro i j k b
    simp only [frame,D.face]
    exact D.reverse i j k b
end SimpleMaps

end QIso.Supplement.SimplyLaced
