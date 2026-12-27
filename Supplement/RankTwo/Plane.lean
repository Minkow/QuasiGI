import Supplement.SmallDegree.Shape
import Supplement.FiveDegree.Width

/-!
# Counting a hyperbolic plane and a four-space

Keep the zero vector in each recurrence, removing it only
when selecting a nonzero endpoint. This retains the factors
needed for the small unitary groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree Hyperbolic SmallDegree
variable [Finite V] [Finite K]

theorem plane (P : Pair O) (d : finrank K V = 2) :
    Nat.card (Shell O 0) ≤ (Nat.card K-1)*(width O+1)+1 ∧
    Nat.card (fullGroup O) ≤ (Nat.card K-1)*(width O+1)*width O := by
  have k : finrank K P.part.rest = 0 := by have := P.rank; omega
  have m : Nat.card (Shell P.residual 0) ≤ Nat.card P.part.rest :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Module.natCard_eq_pow_finrank (K := K) (V := P.part.rest),k,pow_zero] at m
  have t : Nat.card (fullGroup P.residual) ≤ 1 := by
    have b := isom_bits P.residual
    rw [k,zero_mul,pow_zero] at b
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by rw [one_pow]; exact b)
  have h : Nat.card (Shell O 0) ≤ (Nat.card K-1)*(width O+1)+1 := by
    rw [singular_count P,d,show 2-2 = 0 from rfl,pow_zero,one_mul,mul_add _ (width O),mul_one]
    have r := Nat.mul_le_mul_left (Nat.card K) m
    rw [mul_one] at r
    have : 0 < Nat.card K := Nat.card_pos
    omega
  refine ⟨h,(peel_nonzero P).trans ?_⟩
  rw [d,show 2-2 = 0 from rfl,pow_zero,one_mul]
  exact Nat.mul_le_mul (by omega) ((Nat.mul_le_mul_left _ t).trans_eq (mul_one _))

theorem endpoints {q r n m : ℕ} (a : 1 ≤ q) (e : q = r^2)
    (c : n = (q-1)*(q^2*r)+q*m) (b : m ≤ (q-1)*(r+1)+1) :
    n-1 ≤ q^2 * (r^3+1) := by
  have t : n ≤ (q-1)*(q^2*r)+q*((q-1)*(r+1)+1) :=
    c.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left q b) _)
  have l : (q-1)*(q^2*r)+q*((q-1)*(r+1)+1) = (q-1)*(q+1)*(r^3+1)+1 := by
    have h : q^2*r + q*(r+1) + 1 = (q+1)*(r^3+1) := by rw [e]; ring
    rw [mul_assoc (q-1) (q+1),←h]
    have u : q-1+1 = q := Nat.sub_add_cancel a
    calc
      _ = (q-1)*(q^2*r + q*(r+1)) + q := by ring
      _ = _ := by rw [mul_add (q-1) _ 1,mul_one,add_assoc,u]
  have k : (q-1)*(q+1) ≤ q^2 := by
    rw [Nat.sub_mul,one_mul,mul_add q,mul_one,sq]
    omega
  rw [l] at t
  exact (show n-1 ≤ (q-1)*(q+1)*(r^3+1) by omega).trans (Nat.mul_le_mul_right _ k)

end QIso.Supplement.RankTwo
