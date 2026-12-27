import Supplement.RootSystem.Borel
import Supplement.RootSystem.Signs
import Supplement.Bruhat.Cells

/-!
# Bruhat cells for varying fields

Choose the side sent into the positive group. In the
opposite orientation a single rank-one identity replaces
the nonzero upper parameter by a lower parameter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R) [Fintype R]

def cells (g : G) : Prop := ∃ u ∈ D.U, ∃ l, ∃ b ∈ D.B, u * word P l * b = g

theorem cells_one : D.cells 1 :=
  ⟨1,one_mem _,[],1,one_mem _,by simp [word]⟩

theorem right {g b : G} (m : D.cells g) (k : b ∈ D.B) : D.cells (g*b) := by
  obtain ⟨u,a,l,c,h,rfl⟩ := m
  exact ⟨u,a,l,c*b,D.B.mul_mem h k,(mul_assoc _ _ _).symm⟩

theorem extend (l : List I) {u : G} (m : u ∈ D.U) (i : I) :
    D.cells (u*word P l*(P.axis i).s) := by
  refine ⟨u,m,l++[i],1,one_mem _,?_⟩
  rw [mul_one,append,mul_assoc,show word P [i] = (P.axis i).s by simp [word]]

theorem absorb (l : List I) {u g : G} (m : u ∈ D.U)
    (k : word P l*g*(word P l)⁻¹ ∈ D.U) :
    ∃ w ∈ D.U, w * word P l = u * word P l * g :=
  ⟨_,D.U.mul_mem m k,by rw [mul_assoc,inv_mul_cancel_right,←mul_assoc]⟩

theorem cross (l : List I) {u : G} (m : u ∈ D.U) (i : I) (x : K i) :
    D.cells (u * word P l * (P.axis i).X x * (P.axis i).s) := by
  rcases D.either_side l i with p|p
  · obtain ⟨w,b,h⟩ := D.absorb l m (p (move_intro _ ((P.axis i).X_mem x)))
    rw [←h]
    exact D.extend l b i
  by_cases b : x = 0
  · rw [b,Axis.zero,mul_one]
    exact D.extend l m i
  obtain ⟨w,a,h⟩ := D.absorb l m (p (move_intro _ ((P.axis i).Y_mem x⁻¹)))
  rw [mul_assoc _ ((P.axis i).X x),LocalData.gauss _ x b,←mul_assoc,←mul_assoc,←h]
  exact D.right (D.right ⟨w,a,l,1,one_mem _,mul_one _⟩ (mem_sup_right (D.scale i _)))
    (D.in_B i _)

end Chart

end QIso.Supplement.RootSystem
