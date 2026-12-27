import Supplement.TwoLengths.Labels

/-!
# Orienting an integral linear form

Reflect in a simple root on which the form is negative.
The induced permutation on the positive indices preserves
all contributions except this one, so the number of negative
values decreases.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

def eval (f x : V) : ℤ := f.a*x.a + f.b*x.b + f.c*x.c + f.d*x.d

def adjoint : Node → V → V
  | A,f => ⟨-f.a,f.a+f.b,f.c,f.d⟩
  | B,f => ⟨f.a+f.b,-f.b,f.b+f.c,f.d⟩
  | C,f => ⟨f.a,f.b+2*f.c,-f.c,f.c+f.d⟩
  | D,f => ⟨f.a,f.b,f.c+f.d,-f.d⟩

theorem adjoint_action (i : Node) (f x : V) : (adjoint i f).eval x = f.eval (s i x) := by
  cases i <;> simp only [adjoint,eval,s] <;> ring

theorem eval_neg (f x : V) : f.eval (-x) = -f.eval x := by
  change f.eval (V.mk (-x.a) (-x.b) (-x.c) (-x.d)) = _
  simp only [eval]
  ring

theorem evaluate (f : V) (x : V) (h : ∀ i, 0 ≤ f.eval (e i))
    (a : x.positive) : 0 ≤ f.eval x := by
  have t (i : Node) := h i
  have p := t A
  have q := t B
  have r := t C
  have k := t D
  simp only [eval,e,mul_zero,mul_one,zero_add,add_zero] at p q r k
  obtain ⟨a,b,c,d⟩ := a
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg p a) (mul_nonneg q b))
    (mul_nonneg r c)) (mul_nonneg k d)

def loss (f : V) (x : Positive) : ℕ := if f.eval x.val < 0 then 1 else 0
def bad (f : V) : ℕ := ∑ x, f.loss x

theorem gain {f : V} {i : Node} (h : f.eval (e i) < 0) :
    (adjoint i f).loss (Positive.reflect i (Positive.simple i)) < f.loss (Positive.simple i) := by
  rw [show Positive.reflect i (Positive.simple i) = Positive.simple i from Positive.fixed i]
  change (if (adjoint i f).eval (e i) < 0 then 1 else 0 : ℕ) <
    (if f.eval (e i) < 0 then 1 else 0 : ℕ)
  rw [adjoint_action,pivot,eval_neg,if_neg (by omega),if_pos h]
  exact Nat.zero_lt_one

theorem progress {f : V} {i : Node} (h : f.eval (e i) < 0) :
    (adjoint i f).bad < f.bad := by
  unfold bad
  rw [←Equiv.sum_comp (Positive.reflect i) (adjoint i f).loss]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨Positive.simple i,Finset.mem_univ _,gain h⟩
  by_cases a : x = Positive.simple i
  · exact a.symm ▸ (gain h).le
  rw [loss,loss,Positive.moves a,adjoint_action,twice]

end V

end QIso.Supplement.TwoLengths
