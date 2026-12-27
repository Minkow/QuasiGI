import Supplement.Amplification.Product
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Multiplying the character count by a commutator index

The source of the commutator pairing need only commute with the
central labels in the ambient group. Conjugators used to produce
the labels need not preserve this source or its image.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Amplification
open Equiv Unital

variable {A : Type u} [CommGroup A] {J : Type s} [Group J] {ι : A →* G} {j : J →* A} {r : ℕ}

def Weight (ι : A →* G) (j : J →* A) (r : ℕ) : Prop :=
  ∃ (E : Type v) (_ : Group E) (_ : Finite E) (π : E →* G) (C R : Subgroup E),
    Pairing C R ∧ Nat.card R * r^2 ≤ Nat.card E ∧
    (∀ e b, Commute (π e) (ι b)) ∧ ∀ y, ∃ z : C, ι (j y) = π z.val

theorem Weight.visible [Finite X] [Finite A] [Finite J] [Finite Z]
    (h : Weight ι j r) (ρ : G →* Perm X) (c : PrimeLine Z) :
    letI := MulAction.compHom X (ρ.comp ι)
    r * Nat.card J * Nat.card (Visible j X Z) ≤ (Nat.card J - 1) * Nat.card X := by
  obtain ⟨E,_,_,π,C,R,p,e,m,f⟩ := h
  let φ := π.noncommCoprod ι m
  letI := MulAction.compHom X (ρ.comp φ)
  letI := MulAction.compHom X (ρ.comp ι)
  have same (b : A) (x : X) : b • x = MonoidHom.inr E A b • x := by
    change ρ (ι b) x = ρ (π 1 * ι b) x
    rw [map_one,one_mul]
  apply (p.extend A).visible (MonoidHom.inr E A) (Pairing.right_central A) same
    (Pairing.extend_bound A e) c j
  intro y
  obtain ⟨z,b⟩ := f y
  refine ⟨⟨(z.val,1),z.property,one_mem _⟩,fun x => ?_⟩
  change ρ (ι (j y)) x = ρ (π z.val * ι 1) x
  rw [b,map_one,mul_one]

theorem Weight.bound [Finite X] [Finite A] [Finite J] [Finite Z] {k : ℕ}
    (h : Weight ι j r) (ρ : G →* Perm X) (c : PrimeLine Z) (l : 1 < Nat.card J)
    (b : letI := MulAction.compHom X (ρ.comp ι)
         (Nat.card J - 1) * k ≤ Nat.card (Visible j X Z)) :
    r * Nat.card J * k ≤ Nat.card X := by
  have t := (Nat.mul_le_mul_left _ b).trans (h.visible ρ c)
  rw [mul_left_comm] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.sub_pos_of_lt l)

end Amplification

end QIso.Supplement
