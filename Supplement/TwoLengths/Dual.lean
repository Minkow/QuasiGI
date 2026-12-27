import Supplement.TwoLengths.Reflection
import Supplement.TwoLengths.TwoSquares

/-!
# Injecting each length into the same sphere

The linear map reversing the four coordinates doubles
the norm after rescaling the former long end. The second
map sends the long roots to integral vectors of norm two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V
open Node

def dual (x : V) : V := ⟨x.d,x.c,2*x.b,2*x.a⟩

theorem dual_length (x : V) : x.dual.norm = 2*x.norm := by
  simp only [dual,norm]
  ring

theorem dual_inj : Function.Injective dual := by
  intro x y h
  simp only [dual,V.mk.injEq] at h
  ext <;> omega

theorem short.dual {x : V} (h : x.short) : x.dual.long := by
  refine ⟨by rw [dual_length,h]; rfl,dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem positive.dual {x : V} (h : x.positive) : x.dual.positive := by
  simp only [positive,V.dual] at *
  omega

def axes (x : V) : Node → ℤ
  | A => x.d/2
  | B => x.a-x.d/2
  | C => x.b-x.a-x.d/2
  | D => x.c-x.b-x.d/2

theorem long.integral {x : V} (h : x.long) : 2*(x.d/2) = x.d := by
  have k := h.2.2
  omega

theorem axes_inj {x y : V} (a : x.long) (b : y.long) (h : x.axes = y.axes) : x = y := by
  have r := a.integral
  have t := b.integral
  have u := congrFun h A
  have v := congrFun h B
  have w := congrFun h C
  have z := congrFun h D
  simp only [axes] at u v w z
  ext <;> omega

theorem long.shell {x : V} (a : x.long) : TwoSquares.UnitShell x.axes := by
  unfold TwoSquares.UnitShell
  rw [Node.univ]
  simp only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
    reduceCtorEq, or_self, not_false_eq_true,axes]
  obtain ⟨u,h⟩ := a.2.2
  have e : x.d/2 = u := by omega
  have n := a.1
  rw [norm,h] at n
  rw [e]
  linarith only [n]

end V

end QIso.Supplement.TwoLengths
