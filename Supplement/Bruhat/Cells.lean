import Supplement.Bruhat.Borel

/-!
# Right multiplication in a Bruhat cell

Use a positive factor on the left, a word and a Borel factor on
the right. If the last simple root becomes negative, a nonzero
parameter can be moved to the negative group by rank-one Gauss
decomposition.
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

variable [Fintype I]

def cells (g : G) : Prop := ∃ u ∈ D.U, ∃ l, ∃ b ∈ D.B, u * D.n l * b = g

theorem cells_one : D.cells 1 :=
  ⟨1,one_mem _,[],1,one_mem _,by simp [n]⟩

theorem right {g b : G} (m : D.cells g) (k : b ∈ D.B) : D.cells (g*b) := by
  obtain ⟨u,a,l,c,h,rfl⟩ := m
  exact ⟨u,a,l,c*b,D.B.mul_mem h k,(mul_assoc _ _ _).symm⟩

omit [Fintype I] in
theorem n_append (l t : List I) : D.n (l++t) = D.n l * D.n t := by
  rw [n,List.map_append,List.prod_append]; rfl

theorem append (l : List I) {u : G} (m : u ∈ D.U) (i : I) :
    D.cells (u*D.n l*(D.R i).s) := by
  refine ⟨u,m,l++[i],1,one_mem _,?_⟩
  rw [mul_one,n_append,mul_assoc,show D.n [i] = (D.R i).s by simp [n]]

theorem absorb (l : List I) {u g : G} (m : u ∈ D.U)
    (k : D.n l*g*(D.n l)⁻¹ ∈ D.U) :
    ∃ w ∈ D.U, w * D.n l = u * D.n l * g :=
  ⟨_,D.U.mul_mem m k,by rw [mul_assoc,inv_mul_cancel_right,←mul_assoc]⟩

omit [Fintype I] in
theorem gauss (R : Axis K G) (x : K) (h : x ≠ 0) :
    R.X x * R.s = R.Y x⁻¹ * R.scale (-(Units.mk0 x h)) * R.X (-x⁻¹) := by
  unfold Axis.s Axis.reflection Axis.X Axis.Y Axis.scale
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [Axis.upper,Axis.lower,h]

variable [Finite K] {D} (C : D.roots.Cartan)
include C

theorem cross (l : List I) {u : G} (m : u ∈ D.U) (i : I) (x : K) :
    D.cells (u * D.n l * (D.R i).X x * (D.R i).s) := by
  rcases (P.word_root l (P.root i)).signs D.obtuse with p|p
  · have g := move_intro (D.n l) ((D.R i).X_mem x)
    have e : move (D.n l) (D.R i).pos ≤ D.U :=
      (move_le _ (D.pos i).ge).trans
        ((D.rotate l (P.root i)).le.trans (D.in_block (P.mem_positiveRoots.mpr p)))
    obtain ⟨w,b,h⟩ := D.absorb l m (e g)
    rw [←h]
    exact D.append l b i
  by_cases b : x = 0
  · rw [b,Axis.zero,mul_one]
    exact D.append l m i
  have g := move_intro (D.n l) ((D.R i).Y_mem x⁻¹)
  have e : move (D.n l) (D.R i).negRoot ≤ D.U := by
    apply (move_le _ (D.neg i).ge).trans
    rw [D.rotate _ (P.neg (P.root i)),map_neg]
    exact D.in_block (P.mem_positiveRoots.mpr p)
  obtain ⟨w,a,h⟩ := D.absorb l m (e g)
  rw [mul_assoc _ ((D.R i).X x),gauss _ x b,←mul_assoc,←mul_assoc,←h]
  exact D.right (D.right ⟨w,a,l,1,one_mem _,mul_one _⟩ (mem_sup_right (scale_mem C i _)))
    (D.in_B i _)

end LocalData

end QIso.Supplement.SimplyLaced
