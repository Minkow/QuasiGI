import Supplement.Split.Data
import Supplement.Split.Axis

/-!
# Nondegeneracy of an adjacent commutator

For acute roots the two subgroups have trivial intersection.
For roots of inner product minus one, no nonidentity elements
of the two subgroups commute.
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

variable [Fintype I] {x y : Vector I} {g h : G}

theorem separate (r : P.Root x) (s : P.Root y) (k : P.B x y = 1) :
    Disjoint (D.A x) (D.A y) := by
  obtain ⟨R,m⟩ := D.axis r
  apply Subgroup.disjoint_def.mpr
  intro g a b
  rw [←m.pos] at a
  obtain ⟨t,rfl⟩ := a
  have c : R.Y 1 ∈ D.A (-x) := m.neg ▸ R.Y_mem 1
  have u : P.B y (-x) = -1 := by rw [map_neg,P.symm y x,k]
  have e := D.upper y (-x) s (P.neg r) u (commutator_mem_commutator b c)
  have f : 0 ≤ P.B (y + -x) (-x) := by
    rw [map_add P.B,AddMonoidHom.add_apply,u,show P.B (-x) (-x) = 2 from P.neg r]
    decide
  have z := Separation.test R
    (D.commute _ _ (P.add_root s (P.neg r) u) (P.neg r) f _ e _ c)
  rw [z,R.zero]

theorem detects (r : P.Root x) (s : P.Root y) (k : P.B x y = -1) (a : g ∈ D.A x)
    (n : g ≠ 1) (b : h ∈ D.A y) (c : Commute g h) : h = 1 := by
  obtain ⟨R,m⟩ := D.axis r
  rw [←m.pos] at a
  obtain ⟨t,rfl⟩ := a
  have v : 0 ≤ P.B (-x) y := by rw [map_neg P.B,AddMonoidHom.neg_apply,k]; decide
  have u := Separation.reflect R (fun e => n (by rw [e,R.zero])) c fun z =>
    D.commute _ _ (P.neg r) s v _ (m.neg ▸ R.Y_mem z) _ b
  have e := move_intro R.s b
  rw [m.step y s k,u.eq,mul_inv_cancel_right] at e
  have p : P.B y (x+y) = 1 := by
    rw [map_add,P.symm y x,k,show P.B y y = 2 from s]
    decide
  exact Subgroup.disjoint_def.mp (D.separate s (P.add_root r s k) p) b e

end LocalData

end QIso.Supplement.SimplyLaced
