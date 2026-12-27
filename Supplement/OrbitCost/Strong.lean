import Supplement.Panels.Outer

/-!
# Counting ordered pairs of opposite Sylow subgroups

If the positive group suffices to reach a representative of
each position, two elements of that group and one position
determine an ordered pair. This avoids a torus order formula.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels.Chambers
open Subgroup Equiv Hexagon
universe u v w t
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G} {p : ℕ} {D : Chambers P p}

def Strong (D : Chambers P p) : Prop :=
  ∀ g : G, ∃ u ∈ D.U, move (u*g) D.U ∈ D.positions

theorem representative (D : Chambers P p) :
    ∃ n : D.positions → G, ∀ z, ∀ g, move g D.U = z.val → move (n z) D.U = z.val := by
  have b (z : D.positions) : ∃ x : G, ∀ g, move g D.U = z.val → move x D.U = z.val := by
    by_cases h : ∃ g, move g D.U = z.val
    · obtain ⟨g,h⟩ := h
      exact ⟨g,fun _ _ => h⟩
    exact ⟨1,fun g t => (h ⟨g,t⟩).elim⟩
  exact Classical.axiomOfChoice b

variable [Finite G] (h : D.Strong)
include h

theorem Strong.second {b : G} (m : b ∈ D.B) : ∃ v ∈ D.U, v * b ∈ D.torus := by
  obtain ⟨v,a,z⟩ := h (b*D.long)
  have t : v*b ∈ D.B := D.B.mul_mem (le_normalizer a) m
  rw [←mul_assoc,move_mul] at z
  have l : D.U ⊓ move (v*b) D.V = ⊥ := by
    have y := congrArg (move (v*b)) D.disjoint
    simp only [move,aut_inf] at y
    simpa only [move,show MulAut.conj (v*b) • D.U = D.U from move_iff.mpr t,
      Subgroup.smul_bot] using y
  exact ⟨v,a,t,move_iff.mp (D.unique_opposite z l)⟩

theorem Strong.cost : D.torus.index ≤ Nat.card D.U ^ 2 * Nat.card D.positions := by
  obtain ⟨n,d⟩ := D.representative
  let f : D.U × D.U × D.positions → G ⧸ D.torus :=
    fun t => QuotientGroup.mk (t.1.val * n t.2.2 * t.2.1.val)
  have s : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨u,a,z⟩ := h g
    let l : D.positions := ⟨_,z⟩
    have k : move (n l) D.U = move (u*g) D.U := d l _ rfl
    have b : (n l)⁻¹ * (u*g) ∈ D.B := by
      apply move_iff.mp
      rw [move_mul,←k,move_inv]
    obtain ⟨v,m,t⟩ := h.second b
    refine ⟨(⟨u⁻¹,D.U.inv_mem a⟩,⟨v⁻¹,D.U.inv_mem m⟩,l),QuotientGroup.eq.mpr ?_⟩
    change (u⁻¹ * n l * v⁻¹)⁻¹ * g ∈ D.torus
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using t
  have r := Nat.card_le_card_of_surjective _ s
  rw [Nat.card_prod,Nat.card_prod,←mul_assoc,←sq,←Subgroup.index_eq_card] at r
  exact r

end QIso.Supplement.Panels.Chambers
