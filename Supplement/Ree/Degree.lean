import Supplement.Ree.Labels
import Supplement.Shears.Degree

/-!
# At least q² points in any faithful action

The map on the last coordinate is bijective. Reparametrize
by this scalar to apply the character count with a fixed
line of detection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

variable [Finite K]

theorem high_units (a : Kˣ) : ∃ b : Kˣ, high S b = a := by
  obtain ⟨x,e⟩ := high_surjective S a
  have n : x ≠ 0 := fun h => a.ne_zero (e.symm.trans ((high_eq_zero S).mpr h))
  exact ⟨Units.mk0 x n,e⟩

def direction : Shears.Direction (embed S) K K := by
  choose b eq using high_units S
  refine {
    axis := { toFun := fun z => (0,z), map_zero' := rfl, map_add' := by simp }
    nonzero := ?_
    start := fun x => (x,0)
    base := fun a x => (middle S (b a)*x,0)
    pair := (· * ·)
    onto := ?_
    move := fun a t => AddMonoidHom.toMultiplicative.symm (move S (b a) t)
    scale := ?_
    shift := ?_
    conjugate := fun a t => ⟨S.chart.D (b a) * S.chart.U (t,0,0),
      fun x => conjugate S (b a) t (Multiplicative.ofAdd x)⟩ }
  · change plane S 0 1 ≠ 1
    rw [←plane_zero S]
    exact fun h => one_ne_zero (plane_injective S h).2
  · intro u v n z
    exact ⟨z/(u-v),by simp only [←sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr n)]⟩
  · intro a t z
    change (middle S (b a)*0,high S (b a)*(z + t*0)) = (0,(a:K)*z)
    rw [eq,mul_zero,mul_zero,add_zero]
  intro a t x
  change (middle S (b a)*x,high S (b a)*(0+t*x)) = (middle S (b a)*x,0) + (0,(a:K)*(t*x))
  simp [eq]

universe w

theorem degree {X : Type w} [Finite X] (ρ : group S →* Perm X) (i : Function.Injective ρ) :
    Nat.card K ^ 2 ≤ Nat.card X := by
  rw [sq]
  exact (direction S).degree ρ i

end QIso.Supplement.Ree
