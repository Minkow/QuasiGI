import Supplement.Unital.Index

/-!
# Summing central characters over whole orbits

A central character trivial on a point stabilizer has the same property
at every translate. Each nontrivial character is charged to just one
orbit. No transitivity assumption on the permutation action is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Subgroup MulAction Index
universe u v w
variable {G : Type v} [Group G] {C : Subgroup G} {Z : Type u} [CommGroup Z]

namespace Pairing
variable (a : Pairing C) {X : Type w} [MulAction G X]
include a

theorem transport {x y : X} (h : y ∈ orbit G x) :
    (stabilizer G y).subgroupOf C ≤ (stabilizer G x).subgroupOf C := by
  obtain ⟨g,rfl⟩ := h
  intro z m
  have b : z.val • g • x = g • x := m
  have u := Subgroup.mem_center_iff.mp (a.central z.property) g
  rw [←mul_smul,←u,mul_smul] at b
  exact smul_left_cancel g b

variable [Finite G] [Finite X] [Finite Z]
attribute [local instance] Index.finiteHom

theorem total {I : Type u} {r : ℕ} (e : Nat.card G = r^3) (o : Nat.card C = r)
    (c : PrimeLine Z) (f : I → (C →* Z)) (i : Function.Injective f) (n : ∀ j, f j ≠ 1)
    (m : ∀ j, ∃ x : X, (stabilizer G x).subgroupOf C ≤ (f j).ker) :
    r * Nat.card I ≤ Nat.card X := by
  let L := orbitRel.Quotient G X
  let H (w : L) := (stabilizer G w.out).subgroupOf C
  let b (w : L) : Characters Z (H w) := ⟨1,fun _ _ => rfl⟩
  let F (w : L) := {χ : Characters Z (H w) // χ ≠ b w}
  choose x k using m
  let j (z : I) : L := Quotient.mk _ (x z)
  have t (z : I) : (j z).out ∈ orbit G (x z) :=
    orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (j z)))
  let g (z : I) : Σ w, F w := ⟨j z,⟨f z,(a.transport (t z)).trans (k z)⟩,
    fun h => n z (congrArg (fun u : Characters Z (H (j z)) => u.val) h)⟩
  have l : Function.Injective g := fun _ _ h =>
    i (congrArg (fun z : Σ w, F w => z.2.val.val) h)
  letI := Fintype.ofFinite L
  apply (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g l)).trans
  rw [Nat.card_congr (selfEquivSigmaOrbits G X),Nat.card_sigma,Nat.card_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G w.out),←Subgroup.index_eq_card]
  cases isEmpty_or_nonempty (F w) with
  | inl z => simp
  | inr z =>
    obtain ⟨⟨⟨χ,h⟩,v⟩⟩ := z
    have y : χ ≠ 1 := fun e => v (Subtype.ext e)
    have u := a.orbit_bound e o (stabilizer G w.out) c y h
    apply le_trans _ u
    apply Nat.mul_le_mul_left
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (character_count c (H w))

end Pairing

end QIso.Supplement.Unital
