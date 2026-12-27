import Supplement.Ree.Outer
import Supplement.Ree.Degree
import Supplement.Ree.Pair
import Supplement.LinearPair.Quotients
import Supplement.Ree.Short

/-!
# Abstract transport of the Ree bounds

For the order estimates use the degree of the given faithful
restriction. The underlying action need not be transitive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

def Image (T : Type v) [Group T] : Prop :=
  ∃ (F : Type v) (_ : Field F) (_ : Finite F) (_ : CharP F 3) (R : Twist F),
    Nonempty (T ≃* R.chart.short)

namespace Image
variable {T : Type v} [Group T] (w : Image T)
include w

theorem pair : ∃ g h : T, closure {g,h} = ⊤ := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  let e := j.trans (present R)
  exact pair_image e.symm.toMonoidHom e.symm.surjective (generators R)

variable [IsSimpleGroup T]

theorem outer : IsSolvable (Factors.Out T) := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  let e := j.trans (present R)
  letI := e.symm.isSimpleGroup
  exact Outer.transport e.symm (solvable R)

universe w'

theorem estimate {X : Type w'} [Finite X] (ρ : T →* Perm X) (i : Function.Injective ρ) :
    2^7 ≤ Nat.card X ∧ Nat.card (MulAut T) ≤ Nat.card X ^ 8 := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  let e := j.trans (present R)
  letI := e.symm.isSimpleGroup
  have m := degree R (ρ.comp e.symm.toMonoidHom) (i.comp e.symm.injective)
  have t := large R
  have l := (Nat.mul_le_mul (by omega : 26 ≤ Nat.card F - 1) t).trans m
  have r : Nat.card F ≤ Nat.card X := le_trans (by
    simpa using Nat.mul_le_mul_right (Nat.card F) (by omega : 1 ≤ Nat.card F - 1)) m
  refine ⟨by omega,?_⟩
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exact (bound R).trans (Nat.pow_le_pow_left r 8)

end Image

end QIso.Supplement.Ree
