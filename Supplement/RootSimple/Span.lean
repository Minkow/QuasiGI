import Supplement.RootBrackets.Vanish

/-!
# Killing the two simple positive roots suffices

Conjugation supplies the negative root groups. The span
condition in the coroot data then gives the whole group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {H : Type v} [Group H]

theorem apply_conj (π : G →* H) (g x : G) :
    π (MulAut.conj g x) = MulAut.conj (π g) (π x) := by
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,MulAut.conj_apply]

theorem killed_conj {π : G →* H} {g : G} (h : π g = 1) (x : G) :
    π (MulAut.conj g x) = π x := by
  rw [apply_conj,h,MulAut.conj_apply,one_mul,inv_one,mul_one]

theorem kill_reflection (A : Axis K G) {π : G →* H} (h : ∀ x, π (A.X x) = 1) :
    π A.s = 1 := by
  have t : A.s = A.X 1 * MulAut.conj A.s (A.X 1) * A.X 1 := by
    rw [MulAut.conj_apply,Axis.s,A.reflect,mul_inv_cancel_right]
    rfl
  rw [t,map_mul,map_mul,apply_conj,h,map_one,one_mul,one_mul]

variable {P : Coordinates K F G} {π : G →* H}
namespace Apartment
variable (S : Apartment P)
include S

theorem span (a : ∀ x, π (P.A x) = 1) (b : ∀ y, π (P.B y) = 1) :
    π.ker = ⊤ := by
  obtain ⟨_,C,i,_,o⟩ := S.placed
  have r (j : Bool) : C.pos j ≤ π.ker := by
    intro g m
    by_cases t : j = i
    · subst j
      obtain ⟨x,rfl⟩ := show g ∈ Set.range P.B by rw [o.baseB]; exact m
      exact MonoidHom.mem_ker.mpr (b x)
    have e : j = !i := by cases j <;> cases i <;> simp_all
    rw [e] at m
    obtain ⟨x,rfl⟩ := show g ∈ Set.range P.A by rw [o.baseA]; exact m
    exact MonoidHom.mem_ker.mpr (a x)
  have n (j : Bool) : C.neg j ≤ π.ker := by
    rw [←C.swap]
    rintro _ ⟨x,m,rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : π.ker.Normal) _ (r j m) _
  exact C.span π.ker (fun x => r true (C.left.X_mem x)) (fun x => n true (C.left.Y_mem x))
    (fun x => r false (C.right.X_mem x)) (fun x => n false (C.right.Y_mem x))

end Apartment

end QIso.Supplement.Hexagon
