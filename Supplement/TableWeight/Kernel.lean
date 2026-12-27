import Supplement.TableWeight.Interfaces
import Supplement.SimpleOrders.Conversion
import Quasigroup.CarryBudget

/-!
# The capped weight and the subtable kernel

Only this application needs a square estimate for simple groups.
The table bound does not import the recognition or matrix algorithms.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Overlap Equiv Subgroup Finset Primitive
universe u
variable {G α : Type u} [Group G] [Finite G] [Fintype α]

variable (o : JointWeight.OuterMass.{u})
include o

variable (b : SimpleOrders.LogSquare.{u})
include b

theorem capped [Nonempty α] {r : ℝ} (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    (cap : Cap G r) :
    xi G ≤ 100 * Real.sqrt r * Real.logb 2 (Fintype.card α) := by
  apply (SimpleOrders.h29 b cap).trans
  exact (mul_le_mul_of_nonneg_left (bound o P ρ faithful acts)
    (by positivity : 0 ≤ 5 * Real.sqrt r)).trans (le_of_eq (by ring))

open Carry Geometry Follow
variable {P Q : Table α} {H : Stage P} {K : Stage Q} {v : Sheet H K} {l : List Axis.{u}}
  {d c : ℝ}

/-- The action is the actual kernel of the matrix representation on
a known subtable. This lemma does not change either search program. -/
theorem carry (a : Hit v) (D : Cover a.group (space l).T)
    (cost : Cap D.silent (c*d)) (visible : H.level ≤ d) (hc : 0 ≤ c) :
    xi D.matrices.ker ≤ 100 * Real.sqrt c * (d * Real.sqrt d) := by
  haveI : Nonempty ↥H.S := H.present.to_subtype
  have t := capped o b (P.restrict H.closed) (kernelAction a D)
    (kernel_faithful _ _) (kernel_auto _ _) (D.kernel cost)
  rw [Fintype.card_coe] at t
  exact t.trans ((mul_le_mul_of_nonneg_left visible
    (by positivity : 0 ≤ 100 * Real.sqrt (c*d))).trans
      (le_of_eq (by rw [Real.sqrt_mul hc]; ring)))

end QIso.Supplement.TableWeight
