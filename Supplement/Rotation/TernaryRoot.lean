import Supplement.Rotation.Ternary

/-!
# Extracting the directed edge in characteristic three

The square of the product on adjacent edges has displacement
$(e_i+e_k)(e_i^*+e_j^*-e_k^*)$. Two sign changes remove first
the other input coordinates, then the unwanted output coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}

variable (h : (3 : K) = 0) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
  {H : Subgroup (SpecialLinearGroup N K)} {a : Kˣ}

def turn (K : Type v) [Field K] (ij : i ≠ j) (jk : j ≠ k) :=
  (ternary K ij * ternary K jk)^2

include h ik
theorem turn_i (v : N → K) :
    (turn K ij jk • v) i = v i + (v i + v j - v k) := by
  rw [turn,sq]
  simp only [MulAction.mul_smul,ternary_left,ternary_right h,ternary_off _ _ ik.symm jk.symm,
    ternary_off _ _ ij ik]
  ring

theorem turn_j (v : N → K) : (turn K ij jk • v) j = v j := by
  rw [turn,sq]
  simp only [MulAction.mul_smul,ternary_left,ternary_right h,ternary_off _ _ ik.symm jk.symm,
    ternary_off _ _ ij ik]
  linear_combination v k * h

theorem turn_k (v : N → K) :
    (turn K ij jk • v) k = v k + (v i + v j - v k) := by
  rw [turn,sq]
  simp only [MulAction.mul_smul,ternary_left,ternary_right h,ternary_off _ _ ik.symm jk.symm,
    ternary_off _ _ ij ik]
  linear_combination -(v j) * h

omit h ik in
theorem turn_out (v : N → K) {r : N} (a : r ≠ i) (b : r ≠ j) (c : r ≠ k) :
    (turn K ij jk • v) r = v r := by
  simp only [turn,sq,MulAction.mul_smul,ternary_off _ _ a b,ternary_off _ _ b c]

theorem turn_pair :
    turn K ij jk * signs K ik =
      (move K ij 2 * move K jk.symm 2) * (signs K ik * turn K ij jk) := by
  apply Special.columns
  intro l
  funext r
  simp only [MulAction.mul_smul]
  by_cases a : r = i
  · subst r
    rw [turn_i h ij jk ik,pivot,outside _ _ _ ik,outside _ _ _ jk]
    simp only [entry,turn_i h ij jk ik,turn_j h ij jk ik,ij.symm,jk,or_true,true_or,
      or_self,if_true,if_false]
    ring
  by_cases b : r = j
  · subst r
    rw [turn_j h ij jk ik,outside _ _ _ ij.symm,outside _ _ _ jk,entry,entry,turn_j h ij jk ik]
  by_cases c : r = k
  · subst r
    rw [turn_k h ij jk ik,outside _ _ _ ik.symm,pivot]
    simp only [entry,turn_k h ij jk ik,turn_j h ij jk ik,ij.symm,jk,or_true,true_or,
      or_self,if_true,if_false]
    ring
  rw [turn_out ij jk _ a b c,outside _ _ _ a,outside _ _ _ c,entry,entry,turn_out ij jk _ a b c]

theorem ternary_edge (x : ternary K ij ∈ H) (y : ternary K jk ∈ H) :
    move K ij 4 ∈ H := by
  have u := H.pow_mem x 2
  have v := H.pow_mem y 2
  rw [ternary_sq h] at u v
  have z := H.mul_mem u v
  rw [chain ij jk ik] at z
  have m : turn K ij jk ∈ H := H.pow_mem (H.mul_mem x y) 2
  have a := H.mul_mem m z
  rw [turn_pair h ij jk ik] at a
  have b := (H.mul_mem_cancel_right (H.mul_mem z m)).mp a
  have c := H.mul_mem (H.mul_mem v b) (H.inv_mem v)
  have d : signs K jk = signs K jk.symm := by
    apply Special.columns
    intro r
    funext l
    simp only [entry,or_comm]
  have e : MulAut.conj (signs K jk) (move K jk.symm 2) = move K jk.symm 2 := by
    rw [d,MulAut.conj_apply,(same jk.symm 2).eq,mul_inv_cancel_right]
  rw [←MulAut.conj_apply,map_mul,flip ij jk ik,e] at c
  have r := H.mul_mem b (H.inv_mem c)
  rw [_root_.mul_inv_rev,←mul_assoc,mul_inv_cancel_right,
    show (move K ij (-2))⁻¹ = move K ij 2 by
      rw [inv_eq_iff_mul_eq_one,Steinberg.add_move,neg_add_cancel,LinearPair.zero],
    Steinberg.add_move,show (2 : K) + 2 = 4 by norm_num] at r
  exact r

end QIso.Supplement.Rotation
