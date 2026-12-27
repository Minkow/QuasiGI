import Supplement.Gallery.Motion

/-!
# Restricting an automorphism along an embedding

The map is defined only when the image subgroup is preserved.
Preservation of a specified subgroup is then pulled back through
the embedding as a separate condition.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {H G : Type v} [Group H] [Group G] {j : H →* G}
  (e : Function.Injective j) {a : MulAut G} (m : a • j.range = j.range)

def restrict : MulAut H :=
  let t := MonoidHom.ofInjective e
  let s : MulAut j.range :=
    (a.subgroupMap j.range).trans (MulEquiv.subgroupCongr m)
  t.trans (s.trans t.symm)

theorem restrict_apply (x : H) : j (restrict e m x) = a (j x) := by
  let t := MonoidHom.ofInjective e
  let s : MulAut j.range :=
    (a.subgroupMap j.range).trans (MulEquiv.subgroupCongr m)
  exact congrArg Subtype.val (t.apply_symm_apply (s (t x)))

theorem restrict_stable {L : Subgroup H} (h : a • L.map j = L.map j) :
    restrict e m • L = L := by
  ext x
  obtain ⟨y,rfl⟩ := (restrict e m).surjective x
  rw [aut_mem]
  conv_rhs => rw [←mem_map_iff_mem e,restrict_apply,←h,aut_mem,mem_map_iff_mem e]

end QIso.Supplement.Octagon
