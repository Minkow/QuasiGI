import Supplement.Panels.Frame

/-!
# One permutation for both signs

After matching the two signs by commutation, the permutation of the
indices preserves every commutation relation of positive roots.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

namespace Frame
variable (P : Frame I K G)

structure Permutes (A : Subgroup (MulAut G)) : Prop where
  positive : ∀ a : A, ∀ i, ∃ j, a.val • P.pos i = P.pos j
  negative : ∀ a : A, ∀ i, ∃ j, a.val • P.neg i = P.neg j

namespace Permutes
variable {P} {A : Subgroup (MulAut G)} (w : P.Permutes A)

def label (a : A) (i : I) := (w.positive a i).choose

theorem pos (a : A) (i : I) : a.val • P.pos i = P.pos (w.label a i) :=
  (w.positive a i).choose_spec

theorem neg (a : A) (i : I) : a.val • P.neg i = P.neg (w.label a i) := by
  obtain ⟨j,m⟩ := w.negative a i
  rw [P.match_signs (w.pos a i) m,m]

theorem one (i : I) : w.label 1 i = i := by
  apply P.pos_injective
  rw [←w.pos,Subgroup.coe_one,one_smul]

theorem mul (a b : A) (i : I) : w.label (a*b) i = w.label a (w.label b i) := by
  apply P.pos_injective
  rw [←w.pos,Subgroup.coe_mul,mul_smul,w.pos,w.pos]

def action : A →* Perm I where
  toFun a := {
    toFun := w.label a
    invFun := w.label a⁻¹
    left_inv := fun i => by rw [←w.mul,inv_mul_cancel,w.one]
    right_inv := fun i => by rw [←w.mul,mul_inv_cancel,w.one] }
  map_one' := Equiv.ext w.one
  map_mul' a b := Equiv.ext (w.mul a b)

theorem positive_image (a : A) (i : I) : a.val • P.pos i = P.pos (w.action a i) :=
  w.pos a i

theorem preserves : Diagram.Preserves w.action P.adjacent := by
  intro a i j
  unfold adjacent
  rw [←w.positive_image,←w.positive_image]
  apply not_congr
  constructor
  · intro h x t y u
    have b := h _ ((aut_mem (a := a.val)).mpr t) _ ((aut_mem (a := a.val)).mpr u)
    exact a.val.injective (by rw [map_mul,map_mul]; exact b.eq)
  rintro h _ ⟨x,t,rfl⟩ _ ⟨y,u,rfl⟩
  exact (h x t y u).map a.val

theorem pos_fixed {a : A} (h : a ∈ w.action.ker) (i : I) : a.val • P.pos i = P.pos i := by
  rw [w.positive_image,MonoidHom.mem_ker.mp h,Perm.one_apply]

theorem neg_fixed {a : A} (h : a ∈ w.action.ker) (i : I) : a.val • P.neg i = P.neg i := by
  rw [w.neg]
  exact congrArg P.neg (Equiv.congr_fun (MonoidHom.mem_ker.mp h) i)

end Permutes

end Frame

end QIso.Supplement.Panels
