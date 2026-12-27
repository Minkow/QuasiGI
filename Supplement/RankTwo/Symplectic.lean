import Supplement.RankTwo.Degree
import Supplement.RankTwo.Bound
import Supplement.FiveDegree.Cost
import Supplement.Primitive.Compatibility

/-!
# The component estimate for symplectic four-spaces

The residual plane supplies the degree bound. Its sixth power
already covers the order estimate for field sizes at least six.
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

open FullDegree Primitive Factors

theorem cost {q a d : ℕ} (h : 6 ≤ q) (l : q^2 ≤ 1 + d)
    (b : a ≤ 2*((q-1)*q^10)) (j : 2^26 < a) : ComponentCost d (lg a) := by
  have k : 36 ≤ q^2 := Nat.pow_le_pow_left h 2
  have e : (q-1)*q ≤ d := by
    rw [Nat.sub_mul,one_mul,←sq]
    omega
  have t : 2*q^5 ≤ (q-1)^6 := by
    have m := Nat.pow_le_pow_left (by omega : 5*q ≤ 6*(q-1)) 5
    rw [mul_pow,mul_pow] at m
    have u := Nat.mul_le_mul_right ((q-1)^5) (by omega : 2*6^5 ≤ 5^5*(q-1))
    rw [mul_assoc (5^5),mul_comm (q-1) ((q-1)^5),←pow_succ] at u
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^5)
    rw [mul_left_comm]
    rw [mul_assoc 2] at u
    exact (Nat.mul_le_mul_left 2 m).trans u
  have v : a ≤ d^6 := by
    apply b.trans
    apply le_trans _ (Nat.pow_le_pow_left e 6)
    rw [mul_pow]
    calc
      _ ≤ 2*(q*q^10) := by gcongr; omega
      _ = 2*q^5*q^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ t
  exact ⟨fun _ => FiveDegree.from_power (e := 5) (by omega) v (by omega),
    fun _ => False.elim (by omega)⟩

variable [Finite K] [Finite V]

theorem symplectic (d : finrank K V = 4) (s : LowPolar.SplitCase O) (q : 2 < Nat.card K)
    (h : Flat O) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ)
    {a : ℕ} (b : a ≤ Nat.card (MulAut (Projectivization (fullGroup O)))) (j : 2^26 < a) :
    ComponentCost (Nat.card X) (lg a) := by
  obtain ⟨e,m⟩ := bound d s q
  have r : 6 ≤ Nat.card K := by
    by_contra! l
    exact j.not_ge (b.trans (m (by omega)))
  exact cost r (degree d s q h ρ k) (b.trans e) j

end QIso.Supplement.RankTwo
