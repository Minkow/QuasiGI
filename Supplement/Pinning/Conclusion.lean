import Supplement.Pinning.Change
import Supplement.Pinning.Reciprocal
import Supplement.Fork.Cartan

/-!
# Cartan weights follow after a field change on each simple pair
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

open Pin

theorem remote {i j : I} (m : P.B (simple i) (simple j) = 0) (a : Kˣ) :
    Weight (D.R j) ((D.R i).scale a) 1 := by
  have h (x : Vector I) (r : P.Root x) (k : P.B (simple i) x = 0) (g : G)
      (b : g ∈ D.A x) : MulAut.conj ((D.R i).scale a) g = g :=
    (orthogonal (D.R i) a
      (fun t => D.commute _ _ (P.root i) r k.ge _ (D.X_here i t) _ b)
      (fun t => D.commute _ _ (P.neg (P.root i)) r
        (by rw [map_neg P.B,AddMonoidHom.neg_apply,k,neg_zero]) _ (D.Y_here i t) _ b)).mul_inv_cancel
  constructor
  · intro t
    rw [Units.val_one,one_mul]
    exact h _ (P.root j) m _ (D.X_here j t)
  intro t
  rw [inv_one,Units.val_one,one_mul]
  exact h _ (P.neg (P.root j)) (by rw [map_neg,m,neg_zero]) _ (D.Y_here j t)

variable [Fintype I] [Finite K] {η : I → K ≃+* K}

theorem adjacent_weight (w : D.Coherent η) {i j : I} (e : P.Edge i j) (a : Kˣ) :
    Weight ((D.repin η).R j) (((D.repin η).R i).scale a) a⁻¹ := by
  rw [D.same,D.same,relabel_scale]
  apply reciprocal
  · rw [relabel_neg]
    exact (D.neighbors e _).2
  intro t
  rw [relabel_X,relabel_X]
  have h := D.edge_scalar e (unitMap (η i) a⁻¹) (η j t)
  rw [map_inv,inv_inv] at h
  rw [h,map_mul,←w i j e (↑a⁻¹)]
  rfl

theorem cartan (w : D.Coherent η) : (D.repin η).roots.Cartan := by
  intro i j n a
  change Weight ((D.repin η).R i) (((D.repin η).R j).scale a) _
  rcases P.entries D.obtuse n with e|k
  · rw [show P.B (simple i) (simple j) = -1 from e,zpow_neg_one]
    exact D.adjacent_weight w (P.edge_symm e) a
  rw [k,zpow_zero]
  exact (D.repin η).remote ((P.symm _ _).trans k) a

theorem exists_cartan : ∃ η, (D.repin η).roots.Cartan := by
  obtain ⟨η,h⟩ := D.coherent
  exact ⟨η,D.cartan h⟩

end LocalData

end QIso.Supplement.SimplyLaced
