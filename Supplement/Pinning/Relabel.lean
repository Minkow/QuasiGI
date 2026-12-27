import Supplement.Pinning.Turn

/-!
# Changing coordinates by a field automorphism
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Pin
variable (R : Axis K G)

variable (f : K ≃+* K)

def relabel : Axis K G where
  j := R.j.comp (Matrix.SpecialLinearGroup.map f.toRingHom)
  faithful := by
    refine R.faithful.comp ?_
    intro X Y h
    apply Subtype.ext
    ext i j
    exact f.injective (congrArg (fun g : SL(2,K) => g.val i j) h)

theorem relabel_X (t : K) : (relabel R f).X t = R.X (f t) := by
  apply congrArg R.j
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.map,Axis.upper]
  apply Matrix.ext
  simp [Fin.forall_fin_two]

theorem relabel_Y (t : K) : (relabel R f).Y t = R.Y (f t) := by
  apply congrArg R.j
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.map,Axis.lower]
  apply Matrix.ext
  simp [Fin.forall_fin_two]

theorem relabel_pos : (relabel R f).pos = R.pos := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨f t,(relabel_X R f t).symm⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨f.symm t,by rw [relabel_X,f.apply_symm_apply]⟩

theorem relabel_neg : (relabel R f).negRoot = R.negRoot := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨f t,(relabel_Y R f t).symm⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨f.symm t,by rw [relabel_Y,f.apply_symm_apply]⟩

theorem relabel_s : (relabel R f).s = R.s := by
  simp only [Axis.s,Axis.reflection,relabel_X,relabel_Y,map_one,map_neg]

def unitMap (f : K ≃+* K) : Kˣ →* Kˣ := Units.map f.toMonoidHom

theorem relabel_scale (a : Kˣ) : (relabel R f).scale a = R.scale (unitMap f a) := by
  apply mul_right_cancel (b := R.s)
  conv_lhs => rw [←relabel_s R f,←Weight.monomial,Axis.word,relabel_X,relabel_Y,map_neg]
  rw [←Weight.monomial,Axis.word,←map_inv]
  rfl

end Pin

end QIso.Supplement.SimplyLaced
