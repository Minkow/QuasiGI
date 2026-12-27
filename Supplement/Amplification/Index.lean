import Supplement.Unital.Support
import Supplement.Shears.Restricted

/-!
# Charging central labels to larger orbits

Let A act through the center of G. Each supported character of A
which detects J forces a nontrivial C-orbit. The character used for
the commutator pairing can be chosen afresh at each point. Its
codomain need not agree with that of the labels.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Subgroup Index MulAction Shears
universe u v w t s
variable {G : Type v} [Group G] {C R : Subgroup G} {X : Type w}
  {Z : Type t} [CommGroup Z]

namespace Unital.Pairing

variable {A : Type u} [Group A] {J : Type s} [Group J] [MulAction G X] [MulAction A X]
    (a : Unital.Pairing C R) (ι : A →* G) (l : ι.range ≤ center G)
    (action : ∀ (b : A) (x : X), b • x = ι b • x)

include l action in
theorem pull_stabilizer (x : X) {y : X} (m : y ∈ orbit G x) :
    stabilizer A y ≤ stabilizer A x := by
  obtain ⟨g,rfl⟩ := m
  intro b t
  have h : b • g • x = g • x := t
  have e := Subgroup.mem_center_iff.mp (l (show ι b ∈ ι.range from ⟨b,rfl⟩)) g
  rw [action,←mul_smul,←e,mul_smul,←action] at h
  exact smul_left_cancel g h

variable [Finite G]

include a l action in
theorem charge {r : ℕ} (e : Nat.card R * r^2 ≤ Nat.card G)
    (x : X) (u : stabilizer C x ≠ ⊤) :
    r * (stabilizer A x).index ≤ (stabilizer G x).index := by
  obtain ⟨W,_,_,c,χ,n,m⟩ := Index.character a.two u
  have eq : stabilizer A x = (stabilizer G x).comap ι := by
    ext b
    change b • x = x ↔ ι b • x = x
    rw [action]
  rw [eq,Subgroup.index_comap]
  exact a.orbit_bound_over l e (stabilizer G x) c n m

include a l action in
theorem visible [Finite A] [Finite X] [Finite J] [Finite Z] {r : ℕ}
    (e : Nat.card R * r^2 ≤ Nat.card G) (c : PrimeLine Z) (j : J →* A)
    (h : ∀ b, ∃ z : C, ∀ x : X, j b • x = z • x) :
    r * Nat.card J * Nat.card (Visible j X Z) ≤ (Nat.card J - 1) * Nat.card X := by
  apply visible_sum (B := G) c
  · exact fun {_ _} _ p m => (pull_stabilizer ι l action _ m).trans p
  intro x χ t k
  apply a.charge ι l action e x
  intro f
  apply k
  apply MonoidHom.ext
  intro b
  apply t (x := j b)
  change j b • x = x
  obtain ⟨z,p⟩ := h b
  rw [p]
  exact show z ∈ stabilizer C x from f.ge (mem_top _)

end Unital.Pairing

end QIso.Supplement
