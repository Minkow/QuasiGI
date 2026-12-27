import Supplement.BinaryStrings.LongSide

/-!
# The short simple string through the last two positions

Height strictly increases. In the two relevant coordinate
planes this leaves exactly the exchange of the last and
middle coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
namespace V
variable {y z : V}

theorem over_short (a : y.Layer) (u : y.u = 0)
    (b : z.pos) (t : y.ht < z.ht) (h : Between (e C) y z) :
    z.a = 1 ∧ z.u = 0 ∧ z.v = y.v + 1 ∧ z.w = y.w - 1 ∧ y.v ≤ 0 ∧ 0 ≤ y.w := by
  have k := h.equation (measure 0 1 0 0) (by decide) (by simp [read,u])
  have i := h.equation (measure (-(y.v+y.w)) 0 1 1)
    (by simp [read,e,V.v,V.w]) (by rw [read,a.first]; ring)
  simp only [read,zero_mul,one_mul,zero_add,add_zero,neg_mul] at i k
  have d := z.total
  have g := y.total
  rw [a.first,u] at g
  have l := small a.one.2.1
  have r := small a.one.2.2
  have p := b.2.1
  by_cases m : 1 < z.a
  · have e := high_unique b.1 m
    rw [e] at i
    change -((y.v+y.w)*2)+0+0 = 0 at i
    omega
  have a' : z.a = 1 := by
    by_contra n
    have s : z.a = 0 := by omega
    rw [s,mul_zero] at i
    have e := estimate b.1
    have q : z.v ≤ 2 := by nlinarith only [e,sq_nonneg z.a,sq_nonneg z.u,sq_nonneg z.w]
    omega
  rw [a',mul_one] at i
  have b' : z.Layer := ⟨b,a'⟩
  have f := small b'.one.2.1
  have e := small b'.one.2.2
  omega

end V

end QIso.Supplement.TwoLengths
