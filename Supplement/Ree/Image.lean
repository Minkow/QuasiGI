import Supplement.Ree.Outer
import Supplement.Ree.Degree
import Supplement.Ree.Pair
import Supplement.LinearPair.Quotients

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

theorem finite : Finite T := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  exact Finite.of_injective j j.injective

theorem simple : IsSimpleGroup T := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  letI := Ree.simple R
  exact (j.trans (present R)).isSimpleGroup

theorem nonabelian : Diagonal.Nonabelian T := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  exact R.chart.noncommuting (j.trans (present R))

theorem outer : IsSolvable (Factors.Out T) := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  let e := j.trans (present R)
  exact Outer.transport e.symm (solvable R)

universe w'

theorem estimate {X : Type w'} [Finite X] (ρ : T →* Perm X) (i : Function.Injective ρ) :
    27^2 ≤ Nat.card X ∧ Nat.card (MulAut T) ≤ Nat.card X ^ 4 := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  let e := j.trans (present R)
  have m := degree R (ρ.comp e.symm.toMonoidHom) (i.comp e.symm.injective)
  have t := large R
  refine ⟨(Nat.pow_le_pow_left t 2).trans m,?_⟩
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  apply (bound R).trans
  rw [show 8 = 2*4 from rfl,pow_mul]
  exact Nat.pow_le_pow_left m 4

end Image

end QIso.Supplement.Ree
