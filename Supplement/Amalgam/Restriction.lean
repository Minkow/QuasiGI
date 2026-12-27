import Supplement.Amalgam.Extension
import Supplement.Split.Bracket

/-!
# Restricting the local root data to rank two
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin

namespace RankTwo

def vertex (i : I) (b : Bool) := if b then simple i else -simple i

theorem root (P : Form I) (i : I) (b : Bool) : P.Root (vertex i b) := by
  cases b
  · exact P.neg (P.root _)
  exact P.root i

theorem opposite (i : I) (b : Bool) : vertex i (!b) = -vertex i b := by
  cases b <;> simp [vertex]

theorem pairing (P : Form I) (i j : I) (b : Bool) :
    P.B (vertex i b) (vertex j b) = P.B (simple i) (simple j) := by
  cases b
  · simp [vertex]
  rfl

variable (D : LocalData P K G)

private theorem trivial_bracket {x y : Vector I} (r : P.Root x) (t : P.Root y)
    (k : 0 ≤ P.B x y) : ⁅D.A x,D.A y⁆ = ⊥ := by
  rw [eq_bot_iff,commutator_le]
  intro g a h b
  exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (D.commute x y r t k g a h b))

theorem vertex_eq (i : I) (b : Bool) : side (D.frame.axis i) b = D.A (vertex i b) := by
  cases b
  · exact (D.neg i).symm
  exact (D.pos i).symm

variable [Fintype I] [Finite K]

theorem double {i j : I} (e : P.Edge i j) (b : Bool) :
    ⁅D.A (vertex i b),⁅D.A (vertex i b),D.A (vertex j b)⁆⁆ = ⊥ ∧
    ⁅D.A (vertex i (!b)),⁅D.A (vertex i b),D.A (vertex j b)⁆⁆ = D.A (vertex j b) := by
  have p := root P i b
  have t := root P j b
  have k : P.B (vertex i b) (vertex j b) = -1 := (pairing _ _ _ _).trans e
  have r := P.add_root p t k
  have a : P.B (vertex i b) (vertex i b + vertex j b) = 1 := by
    rw [map_add,k,show P.B (vertex i b) (vertex i b) = 2 from p]; decide
  rw [D.bracket p t k,opposite]
  refine ⟨trivial_bracket D p r (by rw [a]; decide),?_⟩
  rw [D.bracket (P.neg p) r (by rw [map_neg P.B,AddMonoidHom.neg_apply,a]),neg_add_cancel_left]

def restrict : RankTwo P K G where
  obtuse := D.obtuse
  F := D.frame
  remote := by
    intro i j h b
    rw [vertex_eq,vertex_eq]
    exact trivial_bracket D (root P i b) (root P j b) (by rw [pairing,h])
  same := by
    intro i j e b
    simp only [vertex_eq]
    exact (double D e b).1
  reverse := by
    intro i j e b
    simp only [vertex_eq]
    exact (double D e b).2

end RankTwo

theorem rankTwo_iff_local [Fintype I] [Finite K] :
    Nonempty (RankTwo P K G) ↔ Nonempty (LocalData P K G) :=
  ⟨fun ⟨D⟩ => ⟨D.toLocal⟩,fun ⟨D⟩ => ⟨RankTwo.restrict D⟩⟩

end QIso.Supplement.SimplyLaced
