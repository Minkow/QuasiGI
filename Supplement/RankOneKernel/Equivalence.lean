import Supplement.RankOneKernel.Embed

/-!
# Injectivity of the simple maps is redundant on a nontrivial fork
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin AxisMap

namespace RankTwo
variable (D : RankTwo P K G)

def maps : SimpleMaps P K G where
  obtuse := D.obtuse
  j i := (D.R i).j
  span := by
    intro H a b
    apply D.F.span
    · intro i
      exact (on_axis (D.R i) true).ge.trans (a i)
    intro i
    exact (on_axis (D.R i) false).ge.trans (b i)
  cross := by
    intro i j k
    unfold X Y
    rw [on_axis,on_axis]
    exact D.cross k true
  remote := by
    intro i j e b
    simp only [on_axis]
    exact D.remote _ _ e b
  same := by
    intro i j e b
    simp only [on_axis]
    exact D.same _ _ e b
  reverse := by
    intro i j e b
    simp only [on_axis]
    exact D.reverse _ _ e b

include D in
theorem nontrivial (i : I) : Nontrivial G :=
  ⟨(D.R i).X 1,(D.R i).X 0,fun k => one_ne_zero ((D.R i).inj k)⟩

end RankTwo

theorem maps_iff [Fintype I] (S : Shape P) :
    (Nontrivial G ∧ Nonempty (SimpleMaps P K G)) ↔ Nonempty (RankTwo P K G) := by
  constructor
  · rintro ⟨h,⟨D⟩⟩
    exact ⟨D.embed S⟩
  rintro ⟨D⟩
  exact ⟨D.nontrivial S.a,⟨D.maps⟩⟩

end QIso.Supplement.SimplyLaced
