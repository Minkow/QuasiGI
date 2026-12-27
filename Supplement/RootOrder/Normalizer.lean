import Supplement.RootOrder.Factor
import Mathlib.GroupTheory.Nilpotent

/-!
# Normality at the first cut

A proper subgroup of a finite p-group has a larger
normalizer. The torus then takes one nonidentity
normalizing element to every point of the first root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

theorem normalizer_witness {p : ℕ} [Fact p.Prime] [Finite G] {U M : Subgroup G}
    (pri : IsPGroup p U) (l : M < U) : ∃ x ∈ U, x ∈ M.normalizer ∧ x ∉ M := by
  letI := pri.isNilpotent
  have u : M.subgroupOf U < ⊤ := lt_top_iff_ne_top.mpr fun e =>
    l.not_ge (subgroupOf_eq_top.mp e)
  have v := (show NormalizerCondition U from normalizerCondition_of_isNilpotent) _ u
  rw [←subgroupOf_normalizer_eq l.le] at v
  obtain ⟨x,h,n⟩ := Set.not_subset.mp v.not_ge
  exact ⟨x.val,x.property,h,n⟩

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
namespace PositiveOrder
variable (P : PositiveOrder C) [Finite G] [Finite K] [Finite F]
include P

theorem proper (i : Bool) : C.tail i 1 < C.tail i 0 := by
  refine lt_of_le_not_ge (C.decreasing i (by decide)) ?_
  intro m
  letI := C.pos_nontrivial i
  obtain ⟨x,h⟩ := exists_ne (1 : C.pos i)
  apply h
  exact Subtype.ext (P.first i (m (C.in_tail (by decide : 0 ≤ 0) (by decide) x.property)) x.property)

theorem one_normalizer (i : Bool) :
    ∃ x ∈ C.root i 0, x ≠ 1 ∧ x ∈ (C.tail i 1).normalizer := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨x,h,m,n⟩ := normalizer_witness (P.primary (ringChar F) i) (P.proper i)
  obtain ⟨a,u,b,v,t⟩ := P.factor i (by decide : 0 < 6) h
  rw [←t] at m n
  refine ⟨b,v,fun f => n (by rw [f,mul_one]; exact u),?_⟩
  exact ((C.tail i 1).normalizer.mul_mem_cancel_left (le_normalizer u)).mp m

theorem normalizes (i : Bool) : C.root i 0 ≤ (C.tail i 1).normalizer := by
  obtain ⟨x,r,n,m⟩ := P.one_normalizer i
  obtain ⟨t,v,w⟩ := C.torus_unit i r n
  let H := (C.tail i 1).normalizer
  have act (y : G) (a : y ∈ C.t.range) : y ∈ H.normalizer :=
    le_normalizer (C.tail_torus i 1 a)
  have d : C.unitRoot i ∈ H := by
    have k := move_intro t⁻¹ (show x ∈ H from m)
    change MulAut.conj t⁻¹ x ∈ move t⁻¹ H at k
    rw [move_iff.mpr (act _ (C.t.range.inv_mem v)),←w,←MulAut.mul_apply,←map_mul,inv_mul_cancel,
      map_one,MulAut.one_apply] at k
    exact k
  intro y b
  by_cases s : y = 1
  · rw [s]; exact one_mem _
  obtain ⟨g,a,e⟩ := C.torus_unit i b s
  have q := move_intro g d
  change MulAut.conj g (C.unitRoot i) ∈ move g H at q
  rw [move_iff.mpr (act g a),e] at q
  exact q

end PositiveOrder

end QIso.Supplement.Hexagon
