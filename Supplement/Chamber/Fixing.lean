import Supplement.Chamber.Semilinear

/-!
# Positive root data determine the opposite action

Fixing the positive root group pointwise forces the reflected
lower entry to be minus one. Once this entry is fixed, conjugation
by the reflection determines every negative root element.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

namespace Axis
variable (R : Axis K G)

theorem fixes_opposite {f : MulAut G} (h : f • R.negRoot = R.negRoot)
    (m : ∀ x, f (R.X x) = R.X x) (t : K) : f (R.Y t) = R.Y t := by
  have u := (aut_mem (a := f)).mpr (R.Y_mem (-1))
  rw [h] at u
  obtain ⟨z,e⟩ := u
  have b : f (R.reflection (-1)) = R.reflection z := by
    unfold reflection
    rw [map_mul,map_mul,m,←e]
  have k := congrArg f (R.reflect 1)
  rw [map_mul,map_mul,m,b,←e] at k
  rw [R.pin k] at b
  have r := congrArg f (R.reflect (-t))
  rw [map_mul,map_mul,m,b,neg_neg,R.reflect,neg_neg] at r
  exact (mul_right_cancel r).symm

theorem agree {f g : MulAut G} (h : f • R.negRoot = R.negRoot)
    (k : g • R.negRoot = R.negRoot) (m : ∀ x, f (R.X x) = g (R.X x))
    (t : K) : f (R.Y t) = g (R.Y t) := by
  have v : (g⁻¹*f) • R.negRoot = R.negRoot := by
    rw [mul_smul,h,inv_smul_eq_iff,k]
  have y := R.fixes_opposite v (fun x => by rw [MulAut.mul_apply,m,MulAut.inv_apply_self]) t
  rw [MulAut.mul_apply] at y
  exact (MulAut.apply_inv_self G g _).symm.trans (congrArg g y)

end Axis

namespace Gallery
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable (D : Gallery C) {a b : D.both}

theorem determined (u : a ∈ D.oriented) (v : b ∈ D.oriented)
    (k : ∀ x, a.val (C.left.X x) = b.val (C.left.X x))
    (l : ∀ x, a.val (C.right.X x) = b.val (C.right.X x)) : a = b := by
  let H := MonoidHom.eqLocus a.val.toMonoidHom b.val.toMonoidHom
  have c : H = ⊤ := C.span H k (C.left.agree (u.2 true) (v.2 true) k)
    l (C.right.agree (u.2 false) (v.2 false) l)
  apply Subtype.ext
  apply MulEquiv.ext
  exact fun x => show x ∈ H by rw [c]; exact mem_top _

end Gallery

end QIso.Supplement.Hexagon
