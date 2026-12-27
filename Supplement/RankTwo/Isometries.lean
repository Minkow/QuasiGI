import Supplement.RankTwo.Plane

/-!
# The order of a four-dimensional unitary group

Pair the factor r cubed plus one with the factor r squared
minus one before discarding either lower-order term.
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

theorem balance (r : ℕ) (h : 1 ≤ r) : (r^3+1)*(r^2-1) ≤ r^5 := by
  rw [Nat.mul_sub,mul_one,add_mul,one_mul,←pow_add,show 3+2 = (5:ℕ) from rfl]
  have m : r^2 ≤ r^3 := Nat.pow_le_pow_right h (by decide)
  omega

theorem isometries (P : Pair O) (d : finrank K V = 4) (q : 2 < Nat.card K)
    (t : Twisted O.s) : Nat.card (fullGroup O) ≤ (width O+1)*width O^15 := by
  have hi : PolarRange O := .inr ⟨d,.inl t,q⟩
  obtain ⟨Q⟩ := hi.complement P
  have k : finrank K P.part.rest = 2 := by have := P.rank; omega
  have w : width P.residual = width O := rfl
  obtain ⟨a,b⟩ := plane Q k
  rw [w] at a b
  have e := FiveDegree.width_square P t
  have c := singular_count P
  rw [d,show 4-2 = 2 from rfl] at c
  have m := endpoints (by omega : 1 ≤ Nat.card K) e c a
  have j := peel_nonzero P
  rw [d,show 4-2 = 2 from rfl] at j
  apply j.trans
  apply le_trans (Nat.mul_le_mul m (Nat.mul_le_mul_left _ b))
  rw [e]
  calc
    _ = ((width O+1)*width O^10) * ((width O^3+1)*(width O^2-1)) := by ring
    _ ≤ ((width O+1)*width O^10) * width O^5 :=
      Nat.mul_le_mul_left _ (balance _ (width_pos O))
    _ = _ := by ring

end QIso.Supplement.RankTwo
