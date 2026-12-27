import Supplement.Suzuki.Action
import Supplement.Ovoid.Squares

/-!
# Reversal and translations suffice for the Suzuki model

The square of the Tits automorphism is squaring. Thus the
diagonals obtained from the commutator argument fill the torus.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

include S in
theorem square_surjective (a : Kˣ) : ∃ b : Kˣ, b^2 = a := by
  obtain ⟨b,e⟩ := (S.σ.surjective.comp S.σ.surjective) (a : K)
  change S.σ (S.σ b) = (a : K) at e
  rw [S.twice] at e
  have n : b ≠ 0 := by
    rintro rfl
    exact a.ne_zero (e.symm.trans (by simp))
  exact ⟨Units.mk0 b n,Units.ext (by simpa using e)⟩

theorem short_eq [Finite K] : S.chart.short = group S := by
  apply S.chart.short_eq
  intro a
  obtain ⟨b,rfl⟩ := square_surjective S a
  exact S.chart.squares (pair S) _

def present [Finite K] : S.chart.short ≃* group S :=
  MulEquiv.subgroupCongr (short_eq S)

end QIso.Supplement.Suzuki
