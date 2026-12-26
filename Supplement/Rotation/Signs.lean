import Supplement.Rotation.Cycle

/-!
# Diagonal sign changes on adjacent pairs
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
open Steinberg

def signs (K : Type v) [Field K] (ij : i ≠ j) :=
  SL.diagonalPair ij (-1 : Kˣ)

theorem entry (ij : i ≠ j) (v : N → K) (l : N) :
    (signs K ij • v) l = (if l = i ∨ l = j then -1 else (1 : K)) * v l := by
  have b : (signs K ij • v) l = (scalars i j (-1 : Kˣ) l : K) * v l :=
    SL.weights ij (-1 : Kˣ) v l
  rw [b]
  by_cases x : l = i
  · simp [scalars,x]
  by_cases y : l = j
  · simp [scalars,y,ij.symm]
  simp [scalars,x,y]

theorem chain (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    signs K ij * signs K jk = signs K ik := by
  apply Special.columns
  intro s
  funext l
  rw [MulAction.mul_smul,entry,entry,entry]
  by_cases x : l = i
  · simp [x,ij,ik]
  by_cases y : l = j
  · simp [y,ij.symm,jk]
  simp [x,y]

theorem same (ij : i ≠ j) (b : K) :
    Commute (signs K ij) (move K ij b) := by
  have t := SL.Signed.move (SL.weights ij (-1 : Kˣ)) ij b
  simp [Equiv.refl_apply,scalars,ij.symm] at t
  exact mul_inv_eq_iff_eq_mul.mp t

theorem flip (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (b : K) :
    MulAut.conj (signs K jk) (move K ij b) = move K ij (-b) := by
  have t := SL.Signed.move (SL.weights jk (-1 : Kˣ)) ij b
  simp [scalars,ij,ik,div_neg] at t
  exact t

end QIso.Supplement.Rotation
