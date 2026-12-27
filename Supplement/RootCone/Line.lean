import Supplement.RootCone.Swaps
import Supplement.PairedForms.Costs

/-!
# Coordinates supplied by a nonzero lower element

Evaluate the commutator at a fixed nonidentity element of
the first group. The last component formula turns the coroot
action into ordinary multiplication in these coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

variable {F G : Type v} [Field F] [Group G]
open Multiplicative

namespace StringPair
variable {R : Axis F G} {B Z : Subgroup G} (q : StringPair R B Z) {b : G} (m : b ∈ B)

include q m
theorem add (x y : F) :
    ⁅R.X (x+y),b⁆ = ⁅R.X x,b⁆ * ⁅R.X y,b⁆ := by
  have h : Commute (R.X y) ⁅R.X x,b⁆ :=
    (StringLaw.quiet q.last (q.inside (commutator_mem_commutator (R.X_mem x) m)) (R.X_mem y)).symm
  rw [add_comm,R.plus]
  calc
    _ = MulAut.conj (R.X y) ⁅R.X x,b⁆ * ⁅R.X y,b⁆ := by
      simp only [commutatorElement_def,MulAut.conj_apply]
      group
    _ = _ := by rw [MulAut.conj_apply,h.mul_inv_cancel]

def line (q : StringPair R B Z) {b : G} (m : b ∈ B) : Multiplicative F →* G where
  toFun x := ⁅R.X x.toAdd,b⁆
  map_one' := by change ⁅R.X 0,b⁆ = 1; rw [R.zero,commutatorElement_one_left]
  map_mul' x y := q.add m _ _

theorem member (x : F) : q.line m (ofAdd x) ∈ Z :=
  q.inside (commutator_mem_commutator (R.X_mem x) m)

theorem origin : q.line m (ofAdd 1) = MulAut.conj R.s b := (q.at_one m).symm

theorem scalar (a : Fˣ) :
    q.line m (ofAdd (a:F)) = MulAut.conj (R.scale a) (q.line m (ofAdd 1)) := by
  rw [q.origin m,←MulAut.mul_apply,←map_mul,←Pin.turn,q.value a m]
  rfl

theorem scale (a : Fˣ) (x : F) :
    MulAut.conj (R.scale a) (q.line m (ofAdd x)) = q.line m (ofAdd (a*x)) := by
  by_cases t : x = 0
  · rw [t,mul_zero,show ofAdd (0:F) = 1 from rfl,map_one,map_one]
  let u := Units.mk0 x t
  change MulAut.conj _ (q.line m (ofAdd (u:F))) = q.line m (ofAdd (↑(a*u) : F))
  rw [q.scalar m (a*u),q.scalar m u,Weight.scale_mul,map_mul,MulAut.mul_apply]

theorem transitive (n : b ≠ 1) : PairedForms.Transitive (q.line m) := by
  constructor
  · rw [q.origin]
    exact fun h => n ((MulAut.conj R.s).injective (h.trans (map_one _).symm))
  intro x h
  let a := Units.mk0 x h
  have k := q.scalar m a
  rw [MulAut.conj_apply,eq_mul_inv_iff_mul_eq] at k
  exact ⟨_,k.symm⟩

end StringPair

end QIso.Supplement.TwoLengths
