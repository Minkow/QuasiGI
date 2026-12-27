import Supplement.Bruhat.Cover
import Supplement.Bruhat.Faithful

/-!
# The full normalizer of the positive group

Every nontrivial relative position contains a negative simple
group. The positive group cannot contain such a group, by the
rank-one fixed-vector argument.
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

variable [Fintype I]

theorem descent {l : List I} (h : move (D.n l) D.U ≠ D.U) :
    ∃ i, (D.R i).negRoot ≤ move (D.n l) D.U := by
  have z : P.word l.reverse ≠ AddMonoidHom.id _ := by
    intro f
    have e : ∀ x, P.word l x = x := fun x => by
      have a := P.reverse_right l x
      rw [f] at a
      exact a
    apply h
    apply le_antisymm
    · apply D.move_block
      intro x m
      rw [D.rotate _ (P.mem_positiveRoots.mp m).1,e]
      exact D.in_block m
    apply D.block_le
    intro x m
    have k := move_le (D.n l) (D.in_block m)
    rwa [D.rotate _ (P.mem_positiveRoots.mp m).1,e] at k
  obtain ⟨i,a⟩ := P.descent D.obtuse z
  have e := move_le (D.n l) (D.in_block (P.mem_positiveRoots.mpr a))
  rw [D.rotate l a.1,map_neg,Form.reverse_right,D.neg] at e
  exact ⟨i,e⟩

variable [Finite K] [Finite G]

theorem impossible (i : I) : ¬(D.R i).negRoot ≤ D.U := by
  intro h
  have z := (D.R i).separate (ringChar K) (D.primary _) h
  rw [inf_eq_left.mpr (D.positive i)] at z
  have q := (D.R i).X_mem 1
  rw [z,mem_bot] at q
  exact one_ne_zero ((D.R i).inj (q.trans (D.R i).zero.symm))

variable [IsSimpleGroup G] {D} (C : D.roots.Cartan)
include C

theorem word_normal {l : List I} (m : D.n l ∈ D.U.normalizer) : D.n l ∈ D.torus := by
  apply neutral C
  by_contra n
  obtain ⟨i,t⟩ := P.descent D.obtuse n
  have y := move_le (D.n l)⁻¹ (D.in_block (P.mem_positiveRoots.mpr t))
  rw [D.unrotate l t.1,map_neg,Form.reverse_left,D.neg,
    move_iff.mpr (D.U.normalizer.inv_mem m)] at y
  exact D.impossible i y

theorem normalizer : D.U.normalizer = D.B := by
  refine le_antisymm ?_ D.normalizes
  intro g hg
  obtain ⟨u,a,l,b,t,rfl⟩ := cover C g
  have m := (D.U.normalizer.mul_mem_cancel_right (D.normalizes t)).mp hg
  have z := (D.U.normalizer.mul_mem_cancel_left (le_normalizer a)).mp m
  exact D.B.mul_mem (D.B.mul_mem (mem_sup_left a) (mem_sup_right (word_normal C z))) t

end LocalData

end QIso.Supplement.SimplyLaced
