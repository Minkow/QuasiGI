import Supplement.Amalgam.Edge

/-!
# Comparing inner automorphisms on the simple labels

An image of a simple subgroup under a word of reflections
is determined by the action on the simple labels. The property
is inherited by commutators.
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

def Determined (H : Subgroup G) : Prop :=
  ∀ g h : G, (∀ i b, move g (D.U i b) = move h (D.U i b)) → move g H = move h H

theorem initial (i : I) (b : Bool) : D.Determined (D.U i b) := fun _ _ e => e i b

variable {D} {H L : Subgroup G}

theorem Determined.bracket (p : D.Determined H) (q : D.Determined L) :
    D.Determined ⁅H,L⁆ := by
  intro g h m
  rw [StringLaw.conjugate,StringLaw.conjugate,p g h m,q g h m]

theorem first (D : RankTwo P K G) (i j : I) (b : Bool) :
    D.Determined (move (D.s i) (D.U j b)) := by
  by_cases k : i = j
  · subst j
    rw [show move (D.s i) (D.U i b) = D.U i (!b) from reflection_side _ _]
    exact D.initial _ _
  rcases P.entries D.obtuse k with e|e
  · rw [(D.exchange e b).1]
    exact (D.initial _ _).bracket (D.initial _ _)
  rw [D.off e b]
  exact D.initial _ _

theorem Determined.moved (p : D.Determined H) (i : I) : D.Determined (move (D.s i) H) := by
  intro g h m
  rw [←move_mul,←move_mul]
  apply p
  intro j b
  rw [move_mul,move_mul]
  exact D.first i j b g h m

theorem Determined.twice (p : D.Determined H) (i : I) :
    move (D.s i) (move (D.s i) H) = H := by
  rw [←move_mul]
  refine (p _ 1 ?_).trans (move_one H)
  intro j b
  rw [move_one,move_mul]
  by_cases k : i = j
  · subst j
    simp only [s,U,reflection_side,Bool.not_not]
  rcases P.entries D.obtuse k with e|e
  · rw [(D.exchange e b).1,(D.exchange e b).2]
  rw [D.off e b,D.off e b]

theorem Determined.turn (p : D.Determined H) (i : I) (a : Kˣ) :
    move (Pin.turn (D.R i) a) H = move (D.s i) H := by
  apply p
  intro j b
  by_cases k : i = j
  · subst j; rw [U,s,turn_side,reflection_side]
  rcases P.entries D.obtuse k with e|e
  · rw [(D.interchange e b a).1,(D.exchange e b).1]
  rw [D.fixed e b a,D.off e b]

end RankTwo

end QIso.Supplement.SimplyLaced
