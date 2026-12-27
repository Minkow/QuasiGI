import Supplement.Amalgam.Generated
import Supplement.Amalgam.Transport

/-!
# The braid relation on generated subgroups

Conjugating a reflection along an edge gives a turn with a
possibly different parameter. The parameter disappears on all
the subgroups constructed from simple labels.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace RankTwo
variable (D : RankTwo P K G)

open Pin StringLaw
variable {i j : I}

theorem commutable (k : P.B (simple i) (simple j) = 0) : Commute (D.s i) (D.s j) := by
  have d : i ≠ j := by rintro rfl; rw [P.base] at k; omega
  have q (b c : Bool) : ⁅D.U i b,D.U j c⁆ = ⊥ := by
    by_cases p : b = c
    · rw [p]; exact D.remote _ _ k c
    have f : b = !c := by cases b <;> cases c <;> simp_all
    rw [f]; exact D.cross d c
  have m (c : Bool) {y : G} (n : y ∈ D.U j c) : Commute (D.s i) y :=
    ((quiet (q true c) ((D.R i).X_mem 1) n).mul_left
      (quiet (q false c) ((D.R i).Y_mem (-1)) n)).mul_left
      (quiet (q true c) ((D.R i).X_mem 1) n)
  exact ((m true ((D.R j).X_mem 1)).mul_right (m false ((D.R j).Y_mem (-1)))).mul_right
    (m true ((D.R j).X_mem 1))

theorem two_steps (e : P.Edge i j) (b : Bool) :
    move (D.s i * D.s j) (D.U i b) = D.U j b := by
  rw [move_mul,(D.exchange (P.edge_symm e) b).1,commutator_comm,(D.exchange e b).2]

theorem Determined.braid {D : RankTwo P K G} {H : Subgroup G} (p : D.Determined H)
    (e : P.Edge i j) :
    move (D.s i) (move (D.s j) (move (D.s i) H)) =
      move (D.s j) (move (D.s i) (move (D.s j) H)) := by
  obtain ⟨a,u⟩ := transported (D.R i) (D.R j) (D.two_steps e true) (D.two_steps e false)
  change D.s i * D.s j * D.s i = _ at u
  rw [←move_mul (D.s i) (D.s j),←move_mul,u,move_mul,move_mul (D.s i) (D.s j),
    ((p.moved j).moved i).turn]

end RankTwo

end QIso.Supplement.SimplyLaced
