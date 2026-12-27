import Supplement.Suzuki.Group

/-!
# Two generators

Conjugating an inverse torus element by a translated involution
and cancelling its torus part gives a root with nonzero first
coordinate. Its orbit covers the first coordinate. Squaring
then fills the central coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

open Ovoid
variable {S} {H : Subgroup (group S)}

theorem first {p : K × K} (d : ∀ a, S.chart.D a ∈ H) (m : S.chart.U p ∈ H) (n : p.1 ≠ 0)
    (x : K) : ∃ y, S.chart.U (x,y) ∈ H := by
  by_cases z : x = 0
  · exact ⟨0,by rw [z,show ((0,0) : K × K) = 0 from rfl,U_zero]; exact H.one_mem⟩
  let a := Units.mk0 (x/p.1) (div_ne_zero z n)
  have b := H.mul_mem (H.mul_mem (d a) m) (H.inv_mem (d a))
  rw [D_move,chart_stretch,stretch,show (a : K)*p.1 = x from div_mul_cancel₀ _ n] at b
  exact ⟨_,b⟩

theorem fill [Finite K] (f : ∀ x, ∃ y, S.chart.U (x,y) ∈ H) (p : K × K) : S.chart.U p ∈ H := by
  obtain ⟨x,y⟩ := p
  obtain ⟨b,m⟩ := f x
  obtain ⟨a,e⟩ := wt_onto S (y-b)
  obtain ⟨c,k⟩ := f a
  have h := H.mul_mem m (H.mul_mem k k)
  rw [U_square,U_mul,chart_shift] at h
  simpa [shift,e] using h


theorem generators (S : Twist K) [Finite K] : ∃ g h : group S, closure {g,h} = ⊤ := by
  obtain ⟨a,n⟩ := unit_ne S
  apply S.chart.generate a (1,0)
  intro H d m
  apply fill
  apply first d m
  change 1 + (a : K)*1 ≠ 0
  rw [mul_one,ne_eq,CharTwo.add_eq_zero]
  exact fun e => n (Units.ext e.symm)

end QIso.Supplement.Suzuki
