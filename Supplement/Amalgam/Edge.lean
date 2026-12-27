import Supplement.Amalgam.Data

/-!
# Rank-one words on the two ends of an edge
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

open Pin StringLaw

theorem StringLaw.interchange (R : Axis K G) (T : Subgroup G) (b : Bool) (a : Kˣ)
    (left : ⁅side R b,⁅side R b,T⁆⁆ = ⊥)
    (right : ⁅T,⁅T,side R b⁆⁆ = ⊥)
    (back : ⁅side R (!b),⁅side R b,T⁆⁆ = T) (cross : ⁅side R (!b),T⁆ = ⊥) :
    move (turn R a) T = ⁅side R b,T⁆ ∧
    move (turn R a) ⁅side R b,T⁆ = T := by
  let C := ⁅side R b,T⁆
  let H := T ⊔ C
  have m : ⁅T,C⁆ = ⊥ := by
    unfold C
    rw [commutator_comm (side R b)]
    exact right
  have x : ⁅side R b,H⁆ = C := block rfl left m
  have y : ⁅side R (!b),H⁆ = T := by
    unfold H
    rw [sup_comm]
    exact block back cross ((commutator_comm _ _).trans m)
  have t := turn_normalizes R a b (normalizes (x.le.trans le_sup_right))
    (normalizes (y.le.trans le_sup_left))
  have f : move (turn R a) (side R (!b)) = side R b := by
    rw [turn_side,Bool.not_not]
  refine ⟨(congrArg (move (turn R a)) y.symm).trans ?_,
    (congrArg (move (turn R a)) x.symm).trans ?_⟩
  · rw [StringLaw.conjugate,f,t,x]
  rw [StringLaw.conjugate,show move (turn R a) (side R b) = side R (!b) from turn_side _ _ _,t,y]

namespace RankTwo
variable (D : RankTwo P K G)

variable {i j : I}

theorem interchange (e : P.Edge i j) (b : Bool) (a : Kˣ) :
    move (turn (D.R i) a) (D.U j b) = ⁅D.U i b,D.U j b⁆ ∧
    move (turn (D.R i) a) ⁅D.U i b,D.U j b⁆ = D.U j b :=
  StringLaw.interchange (D.R i) (D.U j b) b a (D.same _ _ e b)
    (D.same _ _ (P.edge_symm e) b) (D.reverse _ _ e b) (D.cross (P.edge_ne e) b)

theorem exchange (e : P.Edge i j) (b : Bool) :
    move (D.s i) (D.U j b) = ⁅D.U i b,D.U j b⁆ ∧
    move (D.s i) ⁅D.U i b,D.U j b⁆ = D.U j b := by
  simpa only [Pin.turn_one] using D.interchange e b 1

theorem fixed (k : P.B (simple i) (simple j) = 0) (b : Bool) (a : Kˣ) :
    move (turn (D.R i) a) (D.U j b) = D.U j b := by
  have h : i ≠ j := by rintro rfl; rw [P.base] at k; omega
  exact turn_normalizes (D.R i) a b (normalizes ((D.remote _ _ k b).le.trans bot_le))
    (normalizes ((D.cross h b).le.trans bot_le))

theorem off (k : P.B (simple i) (simple j) = 0) (b : Bool) :
    move (D.s i) (D.U j b) = D.U j b := by
  simpa only [Pin.turn_one] using D.fixed k b 1

end RankTwo

end QIso.Supplement.SimplyLaced
