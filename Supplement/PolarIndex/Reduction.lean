import Supplement.PolarIndex.Automorphisms
import Supplement.Threshold.Tests
import Supplement.Residual
import Supplement.LowPolar.Ends

/-!
# Classical quotients below the natural-module threshold

All generation estimates in the comparison are proved here.
In particular, no assumption on abstract simple groups is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Overlap
variable {T : Type v} [Group T] [Finite T] [IsSimpleGroup T]

omit [Finite T] in
theorem SLImage.classical (c : SLImage T) (na : Diagonal.Nonabelian T) :
    ClassicalFrom 0 T := by
  obtain ⟨K,_,_,n,_,⟨e⟩⟩ := c.projective na
  exact ⟨K,Fin n → K,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,⊤,.linear,Nat.zero_le _,⟨e⟩⟩

theorem ClassicalFrom.split (c : ClassicalFrom 0 T)
    (na : Diagonal.Nonabelian T) : SLImage T ∨ LargeClassical T ∨ Threshold.Test T := by
  obtain ⟨K,V,_,_,_,_,_,J,r,_,⟨e⟩⟩ := c
  by_cases z : finrank K V ≤ 6
  · exact (LowPolar.low e r z na).imp id Or.inr
  have h : 7 ≤ finrank K V := by omega
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  by_cases high : 35 < finrank K V
  · exact Or.inr (Or.inl ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,J,r,high,⟨e⟩⟩)
  rcases r.presentation with a|⟨O,a⟩
  · subst J
    have i := LinearImage.model (by omega : 5 ≤ finrank K V)
    exact Or.inl (i.image e.symm.toMonoidHom e.symm.surjective).unrestricted
  subst J
  right; right
  have l : leastIndex T ≤ Threshold.height (1 : T) := le_trans (le_max_left _ _) (le_max_right _ _)
  by_cases d : 9 ≤ finrank K V
  · exact ⟨1,(PolarIndex.direct d (by omega) e).trans (Nat.pow_le_pow_left l _)⟩
  have b := Index.aut_pair (pair_transport e.symm (PolarPair.pair (O := O) h))
  apply Threshold.Square.of_bound _ b
  exact ⟨1,(PolarIndex.medium h (by omega) e).trans (Nat.pow_le_pow_left l _)⟩

end QIso.Supplement
