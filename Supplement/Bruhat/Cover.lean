import Supplement.Bruhat.Cells

/-!
# Covering the whole group

The right stabilizer of the union of cells contains the Borel
subgroup and each simple reflection, hence every simple pair.
This proves the required decomposition without a BN-pair input.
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

def keep : Subgroup G where
  carrier := {g | ∀ x, D.cells x ↔ D.cells (x*g)}
  one_mem' _ := by rw [mul_one]
  mul_mem' := fun {g h} a b x => by rw [←mul_assoc]; exact (a x).trans (b _)
  inv_mem' := fun {g} a x => by simpa using (a (x*g⁻¹)).symm

theorem keep_B : D.B ≤ D.keep := by
  intro g h x
  refine ⟨fun m => D.right m h,fun m => ?_⟩
  simpa only [mul_inv_cancel_right] using D.right m (D.B.inv_mem h)

variable [Finite G] [Finite K] {D} (C : D.roots.Cartan)
include C

theorem multiply {g : G} (m : D.cells g) (i : I) : D.cells (g * (D.R i).s) := by
  obtain ⟨u,a,l,b,k,rfl⟩ := m
  obtain ⟨t,c,r,e⟩ := fold C i _ k
  rw [mul_assoc _ b,e,←mul_assoc,←mul_assoc]
  exact D.right (cross C _ a i t) r

theorem turn (i : I) : (D.R i).s ∈ D.keep := by
  intro g
  refine ⟨fun h => multiply C h i,fun h => ?_⟩
  have e := multiply C h i
  rw [mul_assoc,Axis.s_square] at e
  exact (D.keep_B (mem_sup_right (scale_mem C i (-1))) g).mpr e

theorem cover (g : G) : D.cells g := by
  have p : ∀ i, (D.R i).pos ≤ D.keep :=
    fun i => (D.positive i).trans (le_sup_left.trans D.keep_B)
  have n : ∀ i, (D.R i).negRoot ≤ D.keep := by
    intro i
    rw [←(D.R i).swapped]
    rintro _ ⟨x,h,rfl⟩
    exact D.keep.mul_mem (D.keep.mul_mem (turn C i) (p i h)) (D.keep.inv_mem (turn C i))
  have k : g ∈ D.keep := (D.frame.span _ p n).ge (mem_top _)
  simpa only [one_mul] using (k 1).mp D.cells_one

end LocalData

end QIso.Supplement.SimplyLaced
