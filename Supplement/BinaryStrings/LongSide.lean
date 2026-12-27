import Supplement.ShortPairs.Positions

/-!
# The long group fixes the four transverse short groups

Two common equations force a would-be higher root to
have exactly the original first two transverse coordinates.
The last coordinate cannot increase the height by an integer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
namespace V
variable {x y z : V}

theorem reverse_eval (f z : V) : (-f).eval z = -f.eval z := by
  change -f.a*z.a + -f.b*z.b + -f.c*z.c + -f.d*z.d = _
  unfold eval
  ring

theorem Between.equation (h : Between x y z) (f : V) (a : f.eval x = 0)
    (b : f.eval y = 0) : f.eval z = 0 := by
  have p := h f a.ge b.ge
  have q := h (-f) (by rw [reverse_eval,a,neg_zero]) (by rw [reverse_eval,b,neg_zero])
  rw [reverse_eval] at q
  omega

theorem over_long (a : y.Layer) (w : y.w = 0) (b : z.pos) (t : y.ht < z.ht)
    (h : Between (e B) y z) : False := by
  have i := h.equation (measure (-y.u) 1 0 0) (by simp [read,e,u])
    (by simp [read,a.first])
  have j := h.equation (measure (-y.v) 0 1 0) (by simp [read,e,v])
    (by simp [read,a.first])
  simp only [read,zero_mul,one_mul,add_zero,neg_mul] at i j
  have d := z.total
  have g := y.total
  rw [a.first,w] at g
  have r := a.bounds.1
  rw [w] at r
  have u := small a.one.1
  have v := small a.one.2.1
  have l := estimate b.1
  have f := b.2.1
  by_cases m : 1 < z.a
  · have e := high_unique b.1 m
    subst z
    change - (y.u * 2) + 0 = 0 at i
    change - (y.v * 2) + 0 = 0 at j
    rw [show y.u = 0 by omega,show y.v = 0 by omega] at r
    norm_num at r
  by_cases k : z.a = 1
  · rw [k,mul_one] at i j
    have s := small (Layer.one (x := z) ⟨b,k⟩).2.2
    omega
  have o : z.a = 0 := by omega
  rw [o,mul_zero] at i j
  have s : z.w ≤ 2 := by nlinarith only [l,sq_nonneg z.a,sq_nonneg z.u,sq_nonneg z.v]
  omega

end V

end QIso.Supplement.TwoLengths
