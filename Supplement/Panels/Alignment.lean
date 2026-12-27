import Supplement.Panels.Positions

/-!
# Alignment by inner automorphisms

The relative position opposite to U is unique among the chosen
representatives. Returning along a normalizer element aligns the
second Sylow subgroup without disturbing the first.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

namespace Chambers
variable {P : Frame I K G} {p : ℕ} (D : Chambers P p) [Finite G]

theorem align_position {g : G} (n : D.U ⊓ move g D.U = ⊥) :
    ∃ b ∈ D.B, move g D.U = move b D.V := by
  obtain ⟨b,k,h⟩ := D.cover g
  have m : D.U ⊓ move (b*g) D.U = ⊥ := by
    rw [move_mul]
    have t := congrArg (move b) n
    simp only [move,aut_inf] at t
    simpa only [move,show MulAut.conj b • D.U = D.U from move_iff.mpr k,Subgroup.smul_bot]
      using t
  refine ⟨b⁻¹,D.B.inv_mem k,?_⟩
  rw [←D.unique_opposite h m,move_mul,move_inv]

theorem align [Fact p.Prime] (a : MulAut G) : ∃ g, MulAut.conj g * a ∈ D.both :=
  Opposition.align D.plus D.long D.disjoint (fun _ => D.align_position) a

omit [Finite G] in
theorem polar : D.V ⊓ D.B = ⊥ := by
  let Q := D.long • D.plus
  exact (Q.isPGroup'.inf_normalizer_sylow D.plus).trans
    ((inf_comm D.V D.U).trans D.disjoint)

theorem recover (i : I) : D.V ⊓ (D.B ⊔ P.neg i) = P.neg i := by
  haveI : Finite (K i) := Finite.of_injective (P.axis i).Y (P.axis i).opposite_inj
  exact (D.panel i).recover D.polar (D.negative i)

omit [Finite G] in
theorem detect {H : Subgroup G} (b : D.B ≤ H) {x : G} (k : x ∈ D.V ⊓ H) (n : x ≠ 1) :
    ∃ i, P.neg i ≤ D.V ⊓ H := by
  have w : x ∉ D.B := fun e => n (mem_bot.mp
    (D.polar.le (show x ∈ D.V ⊓ D.B from ⟨k.1,e⟩)))
  obtain ⟨u,t,i,h⟩ := D.has_negative w
  refine ⟨i,le_inf (D.negative i) (h.trans ?_)⟩
  have l : D.U ≤ H := le_normalizer.trans b
  exact (move_le _ l).trans (move_iff.mpr (le_normalizer (H.mul_mem (b t) k.2))).le

end Chambers

end QIso.Supplement.Panels
