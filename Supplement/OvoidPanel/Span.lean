import Supplement.OvoidPanel.Reversal

/-!
# Opposite translation groups generate the simple chart group

Their join is normalized by the diagonal and reversal, hence
normal. This argument requires simplicity only of the embedded
rank-one group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {X A : Type v} [Zero X] [CommGroup A] (C : Ovoid X A)

theorem move_join {M : Type v} [Group M] (g : M) (H K : Subgroup M) :
    move g (H ⊔ K) = move g H ⊔ move g K :=
  Subgroup.map_sup H K (MulAut.conj g).toMonoidHom

variable [Finite X]

theorem diagonal_roots (k : C.Pair) (a : A) :
    move (C.D a) C.roots = C.roots :=
  move_iff.mpr ((C.action k).torus_normalizes a)

theorem diagonal_opposite (k : C.Pair) (a : A) :
    move (C.D a) (move C.W C.roots) = move C.W C.roots := by
  rw [←move_mul,←show C.W * C.D a⁻¹ = C.D a * C.W by rw [C.W_move,inv_inv],
    move_mul,diagonal_roots C k]

theorem both_generate [Nontrivial X] [IsSimpleGroup C.group] (k : C.Pair) :
    C.roots ⊔ move C.W C.roots = ⊤ := by
  let H := C.roots ⊔ move C.W C.roots
  have m : H.normalizer = ⊤ := by
    apply Ovoid.all_in
    · exact fun p => le_normalizer (show C.U p ∈ H from (show C.roots ≤ H from le_sup_left) (show C.U p ∈ C.roots from ⟨p,rfl⟩))
    · intro a
      apply move_iff.mp
      unfold H
      rw [move_join,diagonal_roots C k,diagonal_opposite C k]
    apply move_iff.mp
    unfold H
    rw [move_join,←move_mul,swap_sq,move_one,sup_comm]
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (normalizer_eq_top_iff.mp m)).resolve_left ?_
  intro h
  obtain ⟨x,t⟩ := exists_ne (0 : X)
  have e : C.U x ∈ H := (show C.roots ≤ H from le_sup_left) (show C.U x ∈ C.roots from ⟨x,rfl⟩)
  exact t (C.U_injective ((mem_bot.mp (h.le e)).trans C.U_zero.symm))

end QIso.Supplement.Octagon
