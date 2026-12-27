import Quasigroup.MassConversion

/-!
# Using just the square bound on individual simple factors

The cap is inherited by sections. No bound on the order of
the kernel is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset
universe u

/-- The quadratic estimate is used with multiplicity, once per
nonabelian simple composition factor. -/
def LogSquare : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    bits T ≤ 25 * (factorWeight T)^2

variable {G : Type u} [Group G] {b : ℝ}

theorem simple_conversion [Finite G] [IsSimpleGroup G] (size : LogSquare.{u})
    (na : Nonabelian G) (cap : bits G ≤ b) :
    bits G ≤ 5*Real.sqrt b * factorWeight G := by
  have p := bits_nonneg G
  have nonneg := zero_le_one.trans (factor_pos na)
  have key : Real.sqrt (bits G) ≤ 5 * factorWeight G := by
    rw [← Real.sqrt_sq (show 0 ≤ 5*factorWeight G by positivity)]
    exact Real.sqrt_le_sqrt ((size G na).trans (le_of_eq (by ring)))
  calc
    _ = Real.sqrt (bits G) * Real.sqrt (bits G) := (Real.mul_self_sqrt p).symm
    _ ≤ Real.sqrt b * (5 * factorWeight G) :=
      mul_le_mul (Real.sqrt_le_sqrt cap) key (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem conversion [fin : Finite G] {x : ℝ} (m : Series omegaWeight G x)
    (size : LogSquare.{u}) (cap : Cap G b) :
    xi G ≤ 5*Real.sqrt b*x := by
  revert fin cap
  induction m with
  | nil =>
    intro _ _
    rw [xi_abelian (fun x y => Subsingleton.elim _ _),mul_zero]
  | @step G T _ _ _ a q onto _ ih =>
    intro fin cap
    haveI := Finite.of_surjective _ onto
    have step : xi T ≤ 5 * Real.sqrt b * omegaWeight.value T := by
      by_cases na : Nonabelian T
      · rw [xi_simple na]
        exact simple_conversion size na ((cap.image q onto).simple na)
      · have comm (x y : T) : x*y = y*x := by
          by_contra h
          exact na ⟨x,y,h⟩
        change xi T ≤ 5 * Real.sqrt b * factorWeight T
        rw [xi_abelian comm,factorWeight,if_neg na,mul_zero]
    rw [xi_extension q onto,mul_add]
    exact add_le_add (ih (cap.restrict q.ker.subtype q.ker.subtype_injective)) step

theorem h29 [Finite G] (size : LogSquare.{u}) (cap : Cap G b) :
    xi G ≤ 5*Real.sqrt b*omegaSum G :=
  conversion (omegaWeight.series G) size cap

end QIso.Supplement.SimpleOrders
