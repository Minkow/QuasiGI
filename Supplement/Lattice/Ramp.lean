import Supplement.Lattice.Degree

/-!
# An integral vector along a path

Starting at the branch vertex and moving towards the far end,
assign weights m through one. The squared norm of this vector
is at most m(m+1).
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

def ramp : List I → Vector I
  | [] => 0
  | i::l => ((l.length:ℤ)+1) • simple i + ramp l

theorem ramp_nonneg (l : List I) : 0 ≤ ramp l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    apply add_nonneg _ ih
    intro j
    change (0:ℤ) ≤ ((l.length:ℤ)+1) • simple i j
    rw [zsmul_eq_mul,Int.cast_id]
    exact mul_nonneg (by omega) (by simp [simple]; split <;> norm_num)

namespace Form
variable (P : Form I)

theorem norm_scale_add (a : ℤ) (x y : Vector I) :
    P.B (a • x + y) (a • x + y) =
      a*a*P.B x x + 2*a*P.B x y + P.B y y := by
  simp only [map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,P.symm y x]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

theorem ramp_outside (o : P.Obtuse) {i : I} {l : List I} (n : i ∉ l) :
    P.B (simple i) (ramp l) ≤ 0 := by
  induction l with
  | nil => simp [ramp]
  | cons j l ih =>
    rw [List.mem_cons,not_or] at n
    rw [ramp,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) (o i j n.1)) (ih n.2)

theorem ramp_contact (o : P.Obtuse) {i j : I} {l : List I} (n : i ∉ l)
    (e : P.Edge i j) : P.B (simple i) (ramp (j::l)) ≤ -((j::l).length:ℤ) := by
  rw [ramp,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,
    show P.B (simple i) (simple j) = -1 from e,List.length_cons]
  have h := P.ramp_outside o n
  omega

theorem ramp_norm (o : P.Obtuse) {l : List I} (n : l.Nodup) (c : l.IsChain P.Edge) :
    P.B (ramp l) (ramp l) ≤ (l.length:ℤ)*(l.length+1:ℤ) := by
  induction l with
  | nil => simp [ramp]
  | cons i l ih =>
    rw [List.nodup_cons] at n
    have e : P.B (simple i) (ramp l) ≤ -(l.length:ℤ) := by
      cases l with
      | nil => simp [ramp]
      | cons j t => exact P.ramp_contact o (fun h => n.1 (List.mem_cons_of_mem j h)) c.rel_head
    have z := ih n.2 c.tail
    rw [ramp,P.norm_scale_add,P.base,List.length_cons,Nat.cast_add,Nat.cast_one]
    have g := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*((l.length:ℤ)+1) by omega)
    linarith only [g,z]

end Form

end QIso.Supplement.SimplyLaced
