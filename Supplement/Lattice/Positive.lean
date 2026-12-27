import Supplement.Lattice.Sign
import Supplement.Lattice.Step

/-!
# The positive roots

A simple reflection changes the sign of just its own simple root.
Every nonsimple positive root has a descent by a simple root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

def Pos (x : Vector I) : Prop := P.Root x ∧ 0 ≤ x

theorem simple_pos (i : I) : P.Pos (simple i) :=
  ⟨P.root i,fun j => by simp [simple]; split <;> decide⟩

variable {P} {x : Vector I}

theorem Root.nonzero (e : P.Root x) : x ≠ 0 := by
  rintro rfl
  simp [Root] at e

theorem Root.negative (e : P.Root x) : P.Pos (-x) ↔ x ≤ 0 :=
  ⟨fun h => neg_nonneg.mp h.2,fun h => ⟨P.neg e,neg_nonneg.mpr h⟩⟩

theorem Pos.exclusive (e : P.Pos x) : ¬P.Pos (-x) :=
  fun h => e.1.nonzero (le_antisymm (neg_nonneg.mp h.2) e.2)

theorem Pos.support (e : P.Pos x) : ∃ i, 0 < x i := by
  by_contra! h
  exact e.1.nonzero (le_antisymm h e.2)

theorem Pos.support_off (e : P.Pos x) {i : I} (n : x ≠ simple i) :
    ∃ j, j ≠ i ∧ 0 < x j := by
  by_contra! h
  have m : x = x i • simple i := by
    funext j
    by_cases f : j = i
    · rw [f,Pi.smul_apply,simple_self,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [Pi.smul_apply,simple_other f,smul_zero]
    exact le_antisymm (h j f) (e.2 j)
  have k := P.strict (P.root i) e.1 (Ne.symm n)
  rw [m,map_zsmul,P.base,zsmul_eq_mul,Int.cast_id] at k
  have t : 0 ≤ x i := e.2 i
  exact e.1.nonzero (m.trans (by rw [show x i = 0 by omega,zero_smul]))

variable [Fintype I]

theorem Root.signs (e : P.Root x) (o : P.Obtuse) : P.Pos x ∨ P.Pos (-x) :=
  (P.sign o e).imp (fun t => ⟨e,t⟩) e.negative.mpr

theorem Pos.reflected (e : P.Pos x) (o : P.Obtuse) {i : I} (n : x ≠ simple i) :
    P.Pos (P.reflect i x) := by
  refine ((P.reflect_root i e.1).signs o).resolve_right ?_
  intro a
  obtain ⟨j,k,h⟩ := e.support_off n
  have b : 0 ≤ -(P.reflect i x j) := a.2 j
  rw [reflect_def,Pi.sub_apply,Pi.smul_apply,simple_other k,smul_zero,sub_zero] at b
  omega

theorem Pos.first (e : P.Pos x) : ∃ i, 0 < P.B (simple i) x := by
  by_contra! g
  have h := P.positive x e.1.nonzero
  rw [P.left_expand] at h
  exact h.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (e.2 i) (g i))

theorem Pos.descend (e : P.Pos x) (o : P.Obtuse) (n : ∀ i, x ≠ simple i) :
    ∃ i, P.B (simple i) x = 1 ∧ P.Pos (x-simple i) := by
  obtain ⟨i,h⟩ := e.first
  have t := P.strict (P.root i) e.1 (Ne.symm (n i))
  have d : P.B (simple i) x = 1 := by omega
  have a := e.reflected o (n i)
  rw [reflect_def,d,one_smul] at a
  exact ⟨i,d,a⟩

end Form

end QIso.Supplement.SimplyLaced
