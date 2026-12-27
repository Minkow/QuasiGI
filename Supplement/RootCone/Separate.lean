import Supplement.RootCone.Center

/-!
# Separating a subgroup from the center line

A single strict functional separates all selected root
groups simultaneously. Its pullback of the negative group
contains their product and misses the center line.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include p

omit [IsSimpleGroup G] in
theorem forward (l : List Node) {x : Positive}
    (m : move (RootSystem.word P l) (T.U (-x.val)) ≤ (T.chart h).U) :
    move (RootSystem.word P l) (T.U x.val) ≤ T.opposite h := by
  obtain ⟨π,b⟩ := (T.chart h).permutes l
  rcases b x with ⟨a,_⟩|⟨a,_⟩
  · let g := RootSystem.word P l
    have u : IsPGroup p (move g⁻¹ (T.chart h).U) :=
      ((T.chart h).primary p).map (MulAut.conj g⁻¹).toMonoidHom
    have v := a.le.trans ((T.chart h).root _)
    exact ((T.chart h).separate p x u (RootSystem.Chart.pull_le.mpr v)
      (RootSystem.Chart.pull_le.mpr m)).elim
  exact a.le.trans (T.negative h _)

include h
theorem separate (f : V) (e : 0 < f.eval V.highest) :
    ∃ L : Subgroup G, L ⊓ T.center = ⊥ ∧
      ∀ x : V, x.pos → f.eval x < 0 → T.U x ≤ L := by
  obtain ⟨l,k⟩ := T.orient h f
  let g := RootSystem.word P l
  have a : move g T.center ≤ (T.chart h).U := k _ (Or.inl V.highest_pos) e
  refine ⟨move g⁻¹ (T.opposite h),?_,?_⟩
  · apply smul_left_cancel (MulAut.conj g)
    have v : move g (move g⁻¹ (T.opposite h)) = T.opposite h := by
      rw [←move_mul,mul_inv_cancel,move_one]
    rw [aut_inf,Subgroup.smul_bot,inf_comm]
    change move g T.center ⊓ move g (move g⁻¹ (T.opposite h)) = ⊥
    rw [v]
    exact eq_bot_iff.mpr ((inf_le_inf_right _ a).trans_eq (T.disjoint h p))
  intro x b d
  exact RootSystem.Chart.pull_le.mpr (T.forward h p l (x := ⟨x,b⟩)
    (k (-x) (V.Signed.negative (Or.inl b)) (by rw [V.eval_neg]; omega)))

theorem wing :
    ∃ L : Subgroup G, L ⊓ T.center = ⊥ ∧
      ∀ x : V, x.pos → x.a < 2*x.w → T.U x ≤ L := by
  obtain ⟨L,t,a⟩ := T.separate h p (V.measure 1 0 0 (-2)) (by rw [V.read_top]; omega)
  exact ⟨L,t,fun x k m => a _ k (by rw [V.read]; omega)⟩

end Data

end QIso.Supplement.TwoLengths
