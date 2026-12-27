import Supplement.ShortPairs.RankTwo
import Supplement.ShortPairs.Polarize
import Supplement.ShortPairs.Coefficient

/-!
# The upper short parameter

Start at the inverse image of the central unit. The last
coordinate of the commutator is the square or the norm.
Subtracting it gives a parameter in the middle root group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Multiplicative
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data.Family
variable {P : Frame F K G} {T : Data P} (r : T.Family) {n : K → F}
  (c : Coefficient P n) [Finite G] [IsSimpleGroup G] [Finite F] [Finite K]
  (p : ℕ) [CharP F p] [CharP K p]

def part (n : K → F) (t : K) : G :=
  DoubleString.value (direction P) (r.d 1) (fun a => r.line (ofAdd (n a))) t

omit [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] in
theorem formula (n : K → F) (t : K) :
    ⁅(direction P).X t,r.d 1⁆ = r.part n t * r.line (ofAdd (n t)) :=
  (inv_mul_cancel_right _ _).symm

include c p

theorem part_mem (t : K) : r.part n t ∈ T.U V.shortPlus := by
  by_cases h : t = 0
  · rw [h,part,DoubleString.value,Axis.zero,commutatorElement_one_left,c.zero,
      show ofAdd (0:F) = 1 from rfl,map_one,inv_one,one_mul]
    exact one_mem _
  let a := Units.mk0 t h
  have e : MulAut.conj (Pin.turn (direction P) a) (r.d 1) = r.line (ofAdd (n t)) := by
    rw [r.turn c,mul_one]
    rfl
  have s := (T.double c.weights p).remainder a (r.d_mem 1) (e.symm ▸ r.mem (n t))
  rw [e] at s
  exact s

theorem separate (x y : K) :
    r.part n (x+y) = r.part n y * r.part n x ∧
    r.line (ofAdd (n (x+y))) =
      ⁅(direction P).X x,r.part n y⁆ * r.line (ofAdd (n y)) * r.line (ofAdd (n x)) :=
  (T.double c.weights p).separate (f := fun a => r.line (ofAdd (n a))) (b := r.d 1)
    (fun a => r.mem (n a)) (r.part_mem c p) x y

theorem cross (x y : K) :
    ⁅(direction P).X x,r.part n y⁆ = r.line (ofAdd (n (x+y) - n y - n x)) := by
  apply mul_right_cancel (b := r.line (ofAdd (n y)))
  apply mul_right_cancel (b := r.line (ofAdd (n x)))
  rw [←(r.separate c p x y).2,←map_mul,←map_mul]
  apply congrArg r.line
  change ofAdd (n (x+y)) = ofAdd (n (x+y) - n y - n x + n y + n x)
  congr 1
  ring

end Data.Family

end QIso.Supplement.TwoLengths
