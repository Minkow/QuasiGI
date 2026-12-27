import Supplement.RootSystem.Reversal
import Supplement.RootSystem.Omit

/-!
# Trivial intersection for the reversing word

Each negative simple group normalizes the intersection by
omission. Reversal gives the same conclusion for each positive
simple group. Simplicity then forces triviality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R) [Fintype R]

abbrev V (l : List I) := move (word P l) D.U
abbrev intersection (l : List I) := D.U ⊓ D.V l

variable [Finite G] [∀ i, Finite (K i)] (p : ℕ) [∀ i, CharP (K i) p]

theorem opposite_primary (l : List I) : IsPGroup p (D.V l) :=
  (D.primary p).map (MulAut.conj (word P l)).toMonoidHom

variable {l : List I} {f : Equiv.Perm I} (r : Reverses P l f)
include r

omit [Finite G] [∀ i, Finite (K i)] [∀ i, CharP (K i) p] in
theorem negative (i : I) : P.neg i ≤ D.V l := by
  obtain ⟨j,rfl⟩ := f.surjective i
  rw [←r j]
  exact move_le _ (D.positive j)

include p
theorem invariant : word P l ∈ (D.intersection l).normalizer := by
  apply move_iff.mp
  rw [intersection,move,aut_inf]
  change D.V l ⊓ move (word P l) (D.V l) = _
  rw [V,D.exchange p r,inf_comm]

theorem common_normal : (D.intersection l).Normal := by
  have y : ∀ i, P.neg i ≤ (D.intersection l).normalizer := by
    intro i t m
    have a := D.negative r i
    have h := D.omit_simple p i (D.opposite_primary p l) a
    apply mem_normalizer_fintype
    intro g k
    exact ⟨D.rest_le i ((mem_normalizer_iff.mp (D.minus_normal i m) g).mp (h k)),
      (D.V l).mul_mem ((D.V l).mul_mem (a m) k.2) ((D.V l).inv_mem (a m))⟩
  apply normalizer_eq_top_iff.mp
  refine P.span _ ?_ y
  intro i
  have a := move_le (word P l)⁻¹ (y (f i))
  rw [←r i,move_inv,move_iff.mpr (le_normalizer
    ((D.intersection l).normalizer.inv_mem (D.invariant p r)))] at a
  exact a

theorem disjoint [IsSimpleGroup G] (i : I) : D.U ⊓ D.V l = ⊥ := by
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (D.common_normal p r)).resolve_right ?_
  intro h
  have a : (P.axis i).X 1 ∈ D.intersection l := by rw [h]; exact mem_top _
  have b : (P.axis i).X 1 ∈ (P.axis i).pos ⊓ D.V l := ⟨(P.axis i).X_mem 1,a.2⟩
  rw [(P.axis i).separate p (D.opposite_primary p l) (D.negative r i),mem_bot] at b
  exact one_ne_zero ((P.axis i).inj (b.trans (P.axis i).zero.symm))

end Chart

end QIso.Supplement.RootSystem
