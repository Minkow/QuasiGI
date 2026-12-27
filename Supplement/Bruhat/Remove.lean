import Supplement.Bruhat.Positive

/-!
# A panel subgroup after deleting one simple root

Both rank-one unipotent groups normalize the remainder. If a
p-subgroup contains the opposite root group, its intersection
with the positive group lies in that remainder.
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

theorem rest_moved (i : I) : move (D.R i).s (D.rest i) ≤ D.rest i := by
  apply D.move_block
  intro x hx
  obtain ⟨n,h⟩ := Finset.mem_erase.mp hx
  have e := P.mem_positiveRoots.mp h
  rw [D.motion i x e.1]
  have m : P.reflect i x ≠ simple i := by
    intro a
    have b := congrArg (P.reflect i) a
    rw [Form.reflect_twice,Form.reflect_self] at b
    exact (P.simple_pos i).exclusive (b ▸ e)
  exact D.in_block (Finset.mem_erase.mpr ⟨m,P.mem_positiveRoots.mpr (e.reflected D.obtuse n)⟩)

variable [Finite G]

theorem rest_fixed (i : I) : move (D.R i).s (D.rest i) = D.rest i :=
  move_iff.mpr (mem_normalizer_fintype fun _ h => D.rest_moved i (move_intro _ h))

theorem minus_normal (i : I) : (D.R i).negRoot ≤ (D.rest i).normalizer := by
  have t := move_iff.mp (D.rest_fixed i)
  rw [←(D.R i).swapped]
  rintro _ ⟨g,b,rfl⟩
  exact (D.rest i).normalizer.mul_mem
    ((D.rest i).normalizer.mul_mem t (D.plus_normal i b)) ((D.rest i).normalizer.inv_mem t)

variable [Finite K]

theorem omit_simple (p : ℕ) [CharP K p] (i : I) {V : Subgroup G}
    (h : IsPGroup p V) (k : (D.R i).negRoot ≤ V) : D.U ⊓ V ≤ D.rest i := by
  let M := V ⊓ (D.rest i).normalizer
  let N := M ⊔ D.rest i
  have a : IsPGroup p M := h.to_inf_left
  have b : IsPGroup p N :=
    a.to_sup_of_normal_right' ((D.primary p).to_le (D.rest_le i)) inf_le_right
  have m : (D.R i).negRoot ≤ N := (le_inf k (D.minus_normal i)).trans le_sup_left
  have d := (D.R i).separate p b m
  rintro g ⟨u,v⟩
  obtain ⟨x,y,j,rfl⟩ := D.collect i u
  have c : (D.R i).X x * y ∈ M :=
    ⟨v,mul_mem (D.plus_normal i ((D.R i).X_mem x)) (le_normalizer j)⟩
  have f : (D.R i).X x ∈ N :=
    (N.mul_mem_cancel_right (show y ∈ N from mem_sup_right j)).mp (mem_sup_left c)
  have z : (D.R i).X x ∈ (D.R i).pos ⊓ N := ⟨(D.R i).X_mem x,f⟩
  rw [d,mem_bot] at z
  rwa [z,one_mul]

end LocalData

end QIso.Supplement.SimplyLaced
