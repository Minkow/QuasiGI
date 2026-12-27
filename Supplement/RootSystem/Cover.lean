import Supplement.RootSystem.Cells

/-!
# Cover and normalizer

Right stability under the positive subgroup and the simple
reflections proves the cover. A word in the normalizer has
no negative simple image, so deletion puts it in the torus.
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

def keep : Subgroup G where
  carrier := {g | ∀ x, D.cells x ↔ D.cells (x*g)}
  one_mem' _ := by rw [mul_one]
  mul_mem' := fun {g h} a b x => by rw [←mul_assoc]; exact (a x).trans (b _)
  inv_mem' := fun {g} a x => by simpa using (a (x*g⁻¹)).symm

theorem keep_B : D.B ≤ D.keep := by
  intro g h x
  refine ⟨fun m => D.right m h,fun m => ?_⟩
  simpa only [mul_inv_cancel_right] using D.right m (D.B.inv_mem h)

variable [Finite G]

theorem multiply {g : G} (m : D.cells g) (i : I) : D.cells (g * (P.axis i).s) := by
  obtain ⟨u,a,l,b,k,rfl⟩ := m
  obtain ⟨t,c,r,e⟩ := D.fold i _ k
  rw [mul_assoc _ b,e,←mul_assoc,←mul_assoc]
  exact D.right (D.cross _ a i t) r

theorem turn (i : I) : (P.axis i).s ∈ D.keep := by
  intro g
  refine ⟨fun h => D.multiply h i,fun h => ?_⟩
  have e := D.multiply h i
  rw [mul_assoc,Axis.s_square] at e
  exact (D.keep_B (mem_sup_right (D.scale i (-1))) g).mpr e

theorem cover (g : G) : D.cells g := by
  have p : ∀ i, (P.axis i).pos ≤ D.keep :=
    fun i => (D.positive i).trans (le_sup_left.trans D.keep_B)
  have n : ∀ i, (P.axis i).negRoot ≤ D.keep := by
    intro i
    rw [←(P.axis i).swapped]
    rintro _ ⟨x,h,rfl⟩
    exact D.keep.mul_mem (D.keep.mul_mem (D.turn i) (p i h)) (D.keep.inv_mem (D.turn i))
  have k : g ∈ D.keep := (P.span _ p n).ge (mem_top _)
  simpa only [one_mul] using (k 1).mp D.cells_one

theorem normalizer [∀ i, Finite (K i)] (p : ℕ) [∀ i, CharP (K i) p] :
    D.U.normalizer = D.B := by
  refine le_antisymm ?_ D.normalizes
  intro g hg
  obtain ⟨u,a,l,b,t,rfl⟩ := D.cover g
  have m := (D.U.normalizer.mul_mem_cancel_right (D.normalizes t)).mp hg
  have z := (D.U.normalizer.mul_mem_cancel_left (le_normalizer a)).mp m
  exact D.B.mul_mem (D.B.mul_mem (mem_sup_left a) (mem_sup_right (D.neutral p z))) t

end Chart

end QIso.Supplement.RootSystem
