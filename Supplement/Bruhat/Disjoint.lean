import Supplement.Bruhat.Opposite

/-!
# Disjointness by normality

The common subgroup is contained in every positive remainder,
hence normalized by every simple negative root group. The
interchanging element supplies the positive normalizers.
Simplicity is used only in the final step.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] [Finite K] [Finite G] {l : List I} (w : P.Opposes l)

theorem opposite_primary (l : List I) (p : ℕ) [CharP K p] : IsPGroup p (D.V l) :=
  (D.primary p).map (MulAut.conj (D.n l)).toMonoidHom

include w

theorem common_normal : (D.intersection l).Normal := by
  have y : ∀ i, (D.R i).negRoot ≤ (D.intersection l).normalizer := by
    intro i t m
    have a := D.negative w i
    have h := D.omit_simple (ringChar K) i (D.opposite_primary l _) a
    apply mem_normalizer_fintype
    intro g k
    exact ⟨D.rest_le i ((mem_normalizer_iff.mp (D.minus_normal i m) g).mp (h k)),
      (D.V l).mul_mem ((D.V l).mul_mem (a m) k.2) ((D.V l).inv_mem (a m))⟩
  apply normalizer_eq_top_iff.mp
  refine D.frame.span _ ?_ y
  intro i
  obtain ⟨f,e⟩ := D.flip w
  have a := move_le (D.n l)⁻¹ (y (f i))
  rw [←e,move_inv,move_iff.mpr (le_normalizer
    ((D.intersection l).normalizer.inv_mem (D.invariant w)))] at a
  exact a

theorem disjoint [IsSimpleGroup G] (i : I) : D.U ⊓ D.V l = ⊥ := by
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (D.common_normal w)).resolve_right ?_
  intro h
  have a : (D.R i).X 1 ∈ D.intersection l := by rw [h]; exact mem_top _
  have b : (D.R i).X 1 ∈ (D.R i).pos ⊓ D.V l := ⟨(D.R i).X_mem 1,a.2⟩
  rw [(D.R i).separate (ringChar K) (D.opposite_primary l _) (D.negative w i),mem_bot] at b
  exact one_ne_zero ((D.R i).inj (b.trans (D.R i).zero.symm))

end LocalData

end QIso.Supplement.SimplyLaced
