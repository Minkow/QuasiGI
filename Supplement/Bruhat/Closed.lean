import Supplement.Bruhat.Block

/-!
# Deleting a positive root of minimum height

Every sum introduced by collection has strictly larger height
than either summand. In particular the other root groups generate
a normal subgroup in the group before deletion.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace Form
variable (P : Form I)

structure Closed (S : Finset (Vector I)) : Prop where
  pos : ∀ x ∈ S, P.Pos x
  add : ∀ x ∈ S, ∀ y ∈ S, P.B x y = -1 → x+y ∈ S

variable [Fintype I]

theorem positives : P.Closed P.positiveRoots := by
  refine ⟨fun _ h => P.mem_positiveRoots.mp h,?_⟩
  intro x hx y hy b
  obtain ⟨a,r⟩ := P.mem_positiveRoots.mp hx
  obtain ⟨c,s⟩ := P.mem_positiveRoots.mp hy
  exact P.mem_positiveRoots.mpr ⟨P.add_root a c b,add_nonneg r s⟩

variable {P} {S : Finset (Vector I)} {x : Vector I}

theorem Closed.erase (c : P.Closed S) (h : ∀ y ∈ S, ht x ≤ ht y) :
    P.Closed (S.erase x) := by
  refine ⟨fun y m => c.pos y (Finset.mem_of_mem_erase m),?_⟩
  intro y a z b e
  have f := Finset.mem_of_mem_erase a
  have g := Finset.mem_of_mem_erase b
  refine Finset.mem_erase.mpr ⟨?_,c.add y f z g e⟩
  intro k
  have m := h _ f
  have p := (c.pos _ g).height
  have t := congrArg ht k
  rw [ht_add] at t
  omega

omit [Fintype I] in
theorem Closed.angle (c : P.Closed S) {y : Vector I} (a : x ∈ S) (b : y ∈ S) :
    P.B x y = -1 ∨ 0 ≤ P.B x y := by
  have r := c.pos _ a
  have s := c.pos _ b
  have n : x ≠ -y := fun k => s.exclusive (k ▸ r)
  have t := P.strict r.1 (P.neg s.1) n
  rw [map_neg] at t
  omega

end Form

namespace LocalData
variable (D : LocalData P K G)
variable {S : Finset (Vector I)} {x : Vector I}

theorem normal_rest [DecidableEq (Vector I)] [Finite G] (c : P.Closed S) (h : x ∈ S) :
    D.A x ≤ (D.block (S.erase x)).normalizer := by
  apply D.normalized
  intro y m
  have b := Finset.mem_of_mem_erase m
  have r := c.pos _ h
  have s := c.pos _ b
  rcases c.angle h b with e|e
  · apply (D.upper _ _ r.1 s.1 e).trans
    exact D.in_block (Finset.mem_erase.mpr ⟨fun k => s.1.nonzero (add_eq_left.mp k),
      c.add _ h _ b e⟩)
  apply commutator_le.mpr
  intro g hg t ht'
  rw [commutatorElement_eq_one_iff_commute.mpr (D.commute _ _ r.1 s.1 e g hg t ht')]
  exact one_mem _
end LocalData

end QIso.Supplement.SimplyLaced
