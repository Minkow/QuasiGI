import Supplement.Suzuki.Bounds
import Supplement.LinearPair.Quotients
import Supplement.Suzuki.Short

/-!
# Abstract groups given by a Suzuki permutation model

A presentation supplies the field with its Tits automorphism
and an isomorphism. For the outer-group and order bounds,
simplicity is transported from the abstract group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

def Image (T : Type v) [Group T] : Prop :=
  ∃ (F : Type v) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (R : Twist F),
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
    ∃ n : ℕ, 2^n ≤ Nat.card X ∧ Nat.card (MulAut T) ≤ (2^n)^6 := by
  obtain ⟨F,_,_,_,R,⟨j⟩⟩ := w
  let e := j.trans (present R)
  letI := e.symm.isSimpleGroup
  obtain ⟨n,_,t⟩ := Recognition.field_power (K := F) 2
  refine ⟨n,?_,?_⟩
  · rw [←t]
    exact degree R (ρ.comp e.symm.toMonoidHom) (i.comp e.symm.injective)
  rw [←t,Nat.card_congr (MulAut.congr e).toEquiv]
  exact bound R

end Image

end QIso.Supplement.Suzuki
