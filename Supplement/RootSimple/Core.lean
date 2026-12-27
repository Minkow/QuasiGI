import Supplement.Chamber.Recover

/-!
# A normal subgroup contained in the Borel is trivial

Normality puts it in both opposite normalizers. Its
commutators with the simple root groups lie in the positive
subgroup and in the opposite normalizer at once. The two
simple characters separate the torus elements.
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
namespace Gallery
variable (D : Gallery C) [Finite G] [Finite K] [Finite F]
include D

omit [Finite G] [Finite K] [Finite F] in
theorem inside_both {N : Subgroup G} [N.Normal] (h : N ≤ D.B) :
    N ≤ D.U.normalizer ⊓ D.V.normalizer := by
  have u := h.trans D.b_norm
  refine le_inf u ?_
  have e : move C.longest N = N := move_iff.mpr (by rw [normalizer_eq_top]; exact mem_top _)
  have v := move_le C.longest u
  rw [e,move,aut_normalizer] at v
  exact v

theorem trivial_inside {N : Subgroup G} [N.Normal] (h : N ≤ D.B) : N = ⊥ := by
  have m := D.inside_both h
  apply eq_bot_iff.mpr
  intro x a
  have fix : ∀ y ∈ D.U, MulAut.conj x y = y := by
    intro y b
    have t : ⁅x,y⁆ ∈ N := by
      have t := commutator_mem_commutator a (mem_top y)
      exact (commutator_le_left N ⊤) t
    have k : ⁅x,y⁆ ∈ D.U := by
      have w := move_intro x b
      rw [move_iff.mpr (m a).1] at w
      exact D.U.mul_mem w (D.U.inv_mem b)
    have e := mem_bot.mp ((le_of_eq D.polar) (show ⁅x,y⁆ ∈ D.U ⊓ D.V.normalizer from ⟨k,(m t).2⟩))
    exact (commutatorElement_eq_one_iff_commute.mp e).mul_inv_cancel
  have s := m a
  rw [D.diagonal] at s
  obtain ⟨z,rfl⟩ := s
  have l := fix _ (D.roots true (C.left.X_mem 1))
  have r := fix _ (D.roots false (C.right.X_mem 1))
  rw [C.left_weight,mul_one] at l
  rw [C.right_weight,mul_one] at r
  have j : z = 1 := L.kernel (show L.weights z = 1 from
    Prod.ext (Units.ext (C.left.inj l)) (Units.ext (C.right.inj r)))
  rw [j,map_one]
  exact one_mem _

theorem centerless : center G = ⊥ :=
  D.trivial_inside (by rw [←D.normalizer]; exact center_le_normalizer)

theorem faithful_conjugation : Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [←MonoidHom.ker_eq_bot_iff]
  exact D.trivial_inside (by
    intro x h
    rw [←D.normalizer,←move_iff,move,MonoidHom.mem_ker.mp h,one_smul])

end Gallery

end QIso.Supplement.Hexagon
