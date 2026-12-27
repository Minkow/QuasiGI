import Supplement.Panels.Alignment

/-!
# Recovering both families of simple root groups

An image of a panel meets the opposite subgroup in an image of
a negative root. Descent finds a negative root inside. Applying
the same argument to the inverse forces equality by the antichain
property. The long element may relabel the roots.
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

theorem detect_image {a : MulAut G} (m : a ∈ D.both) (i : I) :
    ∃ j, P.neg j ≤ a • P.neg i := by
  obtain ⟨b,c⟩ := (Opposition.mem_pair _ _).mp m
  have k : a • D.B = D.B := by
    unfold B
    rw [Gallery.aut_normalizer,b]
  let H := D.B ⊔ P.neg i
  have l : D.B ≤ a • H := by
    exact k.ge.trans (aut_le _ le_sup_left)
  have e : a • P.neg i = D.V ⊓ a • H := by
    rw [←D.recover i,aut_inf,c]
  have n : 1 < Nat.card (a • P.neg i : Subgroup G) := by
    rw [aut_card]
    exact nontrivial i
  letI := Finite.one_lt_card_iff_nontrivial.mp n
  obtain ⟨x,t⟩ := exists_ne (1 : (a • P.neg i : Subgroup G))
  rw [e]
  exact D.detect l (x := x.val) (e.le x.property) (fun h => t (Subtype.ext h))

theorem negatives {a : MulAut G} (m : a ∈ D.both) (i : I) :
    ∃ j, a • P.neg i = P.neg j := by
  obtain ⟨j,t⟩ := D.detect_image m i
  obtain ⟨k,r⟩ := D.detect_image (D.both.inv_mem m) j
  have h := aut_le a r
  rw [smul_inv_smul] at h
  have d : k = i := P.neg_le (pointwise_smul_le_pointwise_smul_iff.mp (h.trans t))
  exact ⟨j,le_antisymm (d ▸ h) t⟩

theorem positives {a : MulAut G} (m : a ∈ D.both) (i : I) :
    ∃ j, a • P.pos i = P.pos j := by
  let w := MulAut.conj D.long
  have r : w • D.U = D.V := rfl
  have s : w • D.V = D.U := D.exchange
  obtain ⟨b,c⟩ := (Opposition.mem_pair _ _).mp m
  have h : w*a*w⁻¹ ∈ D.both := by
    apply (Opposition.mem_pair _ _).mpr
    have y : w⁻¹ • D.U = D.V := inv_smul_eq_iff.mpr s.symm
    have z : w⁻¹ • D.V = D.U := inv_smul_eq_iff.mpr r.symm
    rw [mul_smul,mul_smul,y,c,s,mul_smul,mul_smul,z,b,r]
    exact ⟨rfl,rfl⟩
  obtain ⟨j,e⟩ := D.negatives h (D.flip i)
  obtain ⟨j,rfl⟩ := D.flip.surjective j
  have d (u : I) : w • P.pos u = P.neg (D.flip u) := D.opposite u
  refine ⟨j,smul_left_cancel w ?_⟩
  rwa [←d i,←d j,mul_smul,mul_smul,inv_smul_smul] at e

theorem permutes : P.Permutes D.both :=
  ⟨fun a => D.positives a.property,fun a => D.negatives a.property⟩

end Chambers

end QIso.Supplement.Panels
