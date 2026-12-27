import Supplement.Split.Action

/-!
# Choosing root coordinates compatible with all diagonal actions

Transport the simple coordinates by a word. The action of every
diagonal element is determined by the integral inner product.
The choice need not be independent of the transporting word.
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

structure Parameter (x : Vector I) (R : Axis K G) : Prop where
  pos : R.pos = D.A x
  acts : ∀ (v : Vector I) (a : Kˣ) (g : G), D.Acts v a g →
    ∀ t : K, MulAut.conj g (R.X t) = R.X ((↑(a^(P.B x v)) : K)*t)

variable [Fintype I] [Finite K] {D} (C : D.roots.Cartan)
include C

theorem parameter {x : Vector I} (e : P.Root x) : ∃ R, D.Parameter x R := by
  obtain ⟨l,i,rfl⟩ := e.orbit D.obtuse
  refine ⟨D.atRoot l i,(D.chart l i).pos,?_⟩
  intro v a g p t
  have h := (p.unrotate C l i).pos t
  have b := P.word_pair l (simple i) (P.word l.reverse v)
  rw [P.reverse_right] at b
  rw [←b] at h
  change MulAut.conj g (MulAut.conj (D.n l) ((D.R i).X t)) =
    MulAut.conj (D.n l) ((D.R i).X _)
  rw [←h,←MulAut.mul_apply,←map_mul,←MulAut.mul_apply,←map_mul,MulAut.conj_apply (D.n l)⁻¹ g,
    inv_inv,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]

theorem normalize {v x : Vector I} {a : Kˣ} {g : G} (p : D.Acts v a g)
    (e : P.Root x) : move g (D.A x) = D.A x := by
  obtain ⟨R,r⟩ := parameter C e
  rw [←r.pos]
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,(r.acts _ _ _ p t).symm⟩
  rintro _ ⟨t,rfl⟩
  let u := a^(P.B x v)
  refine ⟨_,R.X_mem ((↑(u⁻¹):K)*t),?_⟩
  change MulAut.conj g (R.X _) = _
  rw [r.acts _ _ _ p,←mul_assoc,←Units.val_mul]
  change R.X ((↑(u*u⁻¹):K)*t) = _
  rw [mul_inv_cancel,Units.val_one,one_mul]

end LocalData

end QIso.Supplement.SimplyLaced
