import Supplement.RankTwo.Fields
import Supplement.RankTwo.Unitary
import Supplement.FiveDegree.Cost
import Supplement.Primitive.Budget

/-!
# The component estimate for unitary four-spaces

Above the order cutoff, the fixed field has size at least four.
The central-character degree estimate then covers the whole
automorphism group by the sixth power of the degree.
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

open Hyperbolic Primitive Factors

theorem unitary_log {r a d : ℕ} (h : 4 ≤ r) (l : (r-1)*r^2 ≤ d)
    (b : a ≤ 2*r^16) (j : 2^26 < a) : ComponentCost d (lg a) := by
  have z : 48 ≤ d := (Nat.mul_le_mul (by omega : 3 ≤ r-1) (Nat.pow_le_pow_left h 2)).trans l
  have t : 2*r^4 ≤ (r-1)^6 := by
    have m := Nat.pow_le_pow_left (by omega : 3*r ≤ 4*(r-1)) 4
    rw [mul_pow,mul_pow] at m
    have u := Nat.pow_le_pow_left (by omega : 3 ≤ r-1) 2
    have v := Nat.mul_le_mul_right ((r-1)^4) (by omega : 2*4^4 ≤ 3^4*(r-1)^2)
    rw [mul_assoc,mul_assoc,←pow_add] at v
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^4)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 m).trans v
  have u : a ≤ d^6 := by
    apply b.trans
    apply le_trans _ (Nat.pow_le_pow_left l 6)
    rw [mul_pow,←pow_mul,show 16 = 4+2*6 from rfl,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ t
  exact ⟨fun _ => FiveDegree.from_power (e := 5) (by omega) u (by omega),
    fun _ => False.elim (by omega)⟩

variable [Finite K] [Finite V]

theorem unitary (d : finrank K V = 4) (q : 2 < Nat.card K) (t : Twisted O.s)
    {X : Type w} [Finite X] (ρ : Projectivization (fullGroup O) →* Equiv.Perm X)
    (i : Function.Injective ρ) {a : ℕ}
    (b : a ≤ Nat.card (MulAut (Projectivization (fullGroup O)))) (j : 2^26 < a) :
    ComponentCost (Nat.card X) (lg a) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  obtain ⟨m,k⟩ := unitary_order P d q t
  have h : 4 ≤ width O := by
    by_contra! z
    exact j.not_ge (b.trans (m (by omega)))
  have l := unitary_degree P d q t ρ i
  rw [FiveDegree.width_square P t] at l
  exact unitary_log h l (b.trans (k h)) j

end QIso.Supplement.RankTwo
