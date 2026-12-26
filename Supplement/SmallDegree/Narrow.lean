import Supplement.SmallDegree.Shape
import Supplement.SmallDegree.Prime
import Supplement.FullDegree.Conclusion

/-!
# An order bound for width one

When the normalized second endpoint has no scalar freedom,
each hyperbolic pair saves one power of the field order in the
triangular count. This includes the ternary seven-space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

theorem width_one (f : ∀ x, O.s.σ x = x) (h : ¬ FullDegree.Flat O) : width O = 1 := by
  have c (x : Parameters O) : x.val = 0 := by
    by_contra n
    have t : O.marked = false := Bool.eq_false_iff.mpr (fun m => n (x.property.2 m))
    have k : x.val = O.s.η * O.s.σ x.val := x.property.1
    rw [f] at k
    have b : O.s.η = 1 := mul_right_cancel₀ n (k.symm.trans (one_mul _).symm)
    obtain ⟨q,p⟩ := O.plain t
    apply h
    intro v
    obtain ⟨a,l⟩ := p v
    change O.B v v + a - O.s.η * O.s.σ a = 0 at l
    rw [b,f,one_mul,add_sub_cancel_right] at l
    exact ⟨l,by rw [q]; rfl⟩
  haveI : Subsingleton (Parameters O) := ⟨fun x y => Subtype.ext ((c x).trans (c y).symm)⟩
  haveI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
  exact Nat.card_unique

variable [Finite V] [Finite K]

theorem narrow (h : width O = 1) :
    Nat.card (fullGroup O)^2 ≤ Nat.card K ^ ((finrank K V)^2+2) := by
  generalize e : finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases l : d ≤ 2
    · have b := isom_bits O
      rw [e] at b
      exact b.trans (Nat.pow_le_pow_right Nat.card_pos (by nlinarith))
    obtain ⟨P⟩ := PolarIndex.pair O (by omega)
    have r := P.rank
    have u := ih (finrank K P.part.rest) (by omega) (O := P.residual) h rfl
    have a := Nat.pow_le_pow_left (peel P h) 2
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at a
    apply a.trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)).trans
    rw [←pow_add,←pow_add,r,←e,r]
    apply le_of_eq
    congr 1
    rw [show 2 + finrank K P.part.rest - 2 = finrank K P.part.rest by omega]
    ring

theorem seven_three (O : Model K V) (h : finrank K V = 7) (q : Nat.card K = 3) :
    Nat.card (MulAut (Projectivization (fullGroup O)))^2 ≤ 2^87 := by
  have m : ¬ Flat O := by intro f; obtain ⟨n,d,_⟩ := FullDegree.split f; omega
  have p : (Nat.card K).Prime := by rw [q]; decide
  have a := narrow (width_one (prime_fixed p O.s.σ) m)
  have b := Nat.pow_le_pow_left (from_five O (by omega)) 2
  rw [mul_pow,mul_pow,Nat.card_units,q] at b
  rw [q,h] at a
  exact b.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)).trans (by decide))

end QIso.Supplement.SmallDegree
