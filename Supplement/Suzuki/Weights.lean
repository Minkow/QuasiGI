import Supplement.Suzuki.Norm

/-!
# Torus weights on the two root coordinates

The weight on the central coordinate is bijective but not additive.
Its inverse on the units is the exponent θ − 1.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

def wt (a : K) := a * S.σ a

@[simp] theorem wt_zero : wt S 0 = 0 := by simp [wt]
@[simp] theorem wt_one : wt S 1 = 1 := by simp [wt]
@[simp] theorem wt_mul (a b : K) : wt S (a*b) = wt S a * wt S b := by
  simp only [wt,map_mul]
  ring

@[simp] theorem wt_eq_zero {a : K} : wt S a = 0 ↔ a = 0 := by simp [wt]

theorem wt_twist (a : K) : S.σ (wt S a) = a * wt S a := by
  rw [wt,map_mul,S.twice]
  ring

theorem wt_injective : Function.Injective (wt S) := by
  intro a b e
  by_cases n : b = 0
  · subst b
    rwa [wt_zero,wt_eq_zero] at e
  have m := congrArg S.σ e
  rw [wt_twist,wt_twist,e] at m
  exact mul_right_cancel₀ (mt (wt_eq_zero S).mp n) m

theorem wt_onto [Finite K] : Function.Surjective (wt S) :=
  Finite.surjective_of_injective (wt_injective S)

include S in
theorem unit_ne [Finite K] : ∃ a : Kˣ, a ≠ 1 := by
  haveI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [Nat.card_units]
    have := S.size
    omega)
  exact exists_ne 1

theorem moves [Finite K] : ∃ x : K, S.σ x ≠ x := by
  obtain ⟨a,h⟩ := unit_ne S
  refine ⟨a,fun e => h (Units.ext ?_)⟩
  have d := S.twice (a : K)
  rw [e,e,sq] at d
  exact mul_left_cancel₀ a.ne_zero (d.symm.trans (mul_one _).symm)

theorem skew [Finite K] : ∃ x : K, S.σ x ≠ x^2 := by
  obtain ⟨x,h⟩ := moves S
  exact ⟨x,fun e => h (S.σ.injective ((S.twice x).trans e.symm))⟩

theorem wt_not_add [Finite K] : ¬ ∀ x y : K, wt S (x+y) = wt S x + wt S y := by
  obtain ⟨x,h⟩ := moves S
  intro a
  have c := a x 1
  simp only [wt,map_add,map_one] at c
  rw [show (x+1)*(S.σ x+1) = x*S.σ x + 1*1 + (S.σ x+x) by ring,add_eq_left] at c
  exact h (CharTwo.add_eq_zero.mp c)

def stretch (a : K) (p : K × K) : K × K := (a*p.1, wt S a * p.2)

@[simp] theorem stretch_one (p : K × K) : stretch S 1 p = p := by simp [stretch]
@[simp] theorem stretch_zero (a : K) : stretch S a 0 = 0 := by simp [stretch]

theorem stretch_mul (a b : K) (p : K × K) :
    stretch S a (stretch S b p) = stretch S (a*b) p := by
  simp [stretch,mul_assoc]

theorem stretch_norm (a : K) (p : K × K) :
    norm S (stretch S a p) = (a * wt S a) * norm S p := by
  simp only [stretch,norm,map_mul,wt_twist]
  unfold wt
  ring

end QIso.Supplement.Suzuki
