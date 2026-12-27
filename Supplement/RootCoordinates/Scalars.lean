import Supplement.RootCoordinates.Order

/-!
# Using the two simple-root characters as independent scalars

The map N on the short root field is extended by zero. It is
cubing in the split case and the relative norm in the triality
case. Only the specializations to actual root fields will need
the distinction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

namespace Coordinates
variable (P : Coordinates K F G)

def N (x : K) : F := if h : x = 0 then 0 else P.down (Units.mk0 x h)

@[simp] theorem N_zero : P.N 0 = 0 := by simp [N]

@[simp] theorem N_unit (u : Kˣ) : P.N u = P.down u := by simp [N]

@[simp] theorem N_one : P.N 1 = 1 := by
  simpa only [Units.val_one,map_one] using P.N_unit 1

theorem N_ne {x : K} (n : x ≠ 0) : P.N x ≠ 0 := by
  rw [N,dif_neg n]
  exact Units.ne_zero _

end Coordinates

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}

structure Apartment (P : Coordinates K F G) : Prop where
  placed : ∃ (L : Edge F K) (C : Coroots L G) (i : Bool), Relations C ∧ Orientation P C i
  included : ∀ a : Fˣ, (P.lift a : K) = algebraMap F K a
  independent : ∀ x : Kˣ, ∀ y : Fˣ, ∃ a b, a^2/P.lift b = x ∧ b^2/P.down a = y
  sign : P.down (-1) = -1
  large : 2 < Nat.card K

namespace Apartment

theorem split [Finite F] (C : Coroots (Edge.split F) G) (R : Relations C)
    (s : 2 < Nat.card F) : Apartment (Coordinates.split C) := by
  refine ⟨⟨_,C,true,R,Orientation.split C⟩,fun _ => rfl,?_,?_,s⟩
  · intro x y
    obtain ⟨⟨b,a⟩,e⟩ := (Edge.split F).coordinates.surjective (y,x)
    change (b^2 / a^3,a^2 / norm F b) = (y,x) at e
    rw [Coordinates.norm_self] at e
    exact ⟨a,b,congrArg Prod.snd e,congrArg Prod.fst e⟩
  change (-1 : Fˣ)^3 = -1
  exact (by decide : Odd 3).neg_one_pow

theorem triality [Finite K] [Finite F] {h : Module.finrank F K = 3}
    (C : Coroots (Edge.cubic h) G) (R : Relations C) (s : 2 < Nat.card K) :
    Apartment (Coordinates.triality C) := by
  refine ⟨⟨_,C,false,R,Orientation.triality C⟩,fun _ => rfl,?_,(Edge.cubic h).norm_sign,s⟩
  intro x y
  obtain ⟨⟨a,b⟩,e⟩ := (Edge.cubic h).coordinates.surjective (x,y)
  exact ⟨a,b,congrArg Prod.fst e,congrArg Prod.snd e⟩

end Apartment

end QIso.Supplement.Hexagon
