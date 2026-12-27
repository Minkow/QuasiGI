import Supplement.Hexagon.RankOne
import Mathlib.Data.Int.Interval

/-!
# Integral roots of squared length two

Coordinates are indexed by the simple roots. A positive definite
integral pairing distinguishes every vector by its values on the
coordinate basis. Two distinct roots have inner product at most one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

abbrev Vector (I : Type u) := I → ℤ

def simple (i : I) : Vector I := fun j => if j = i then 1 else 0

@[simp] theorem simple_self (i : I) : simple i i = 1 := if_pos rfl

theorem simple_other {i j : I} (h : j ≠ i) : simple i j = 0 := if_neg h

theorem expand [Fintype I] (v : Vector I) : ∑ i, v i • simple i = v := by
  funext i
  simp [sum_apply,simple,mul_ite]

structure Form (I : Type u) where
  B : Vector I →+ Vector I →+ ℤ
  symm : ∀ x y, B x y = B y x
  positive : ∀ x, x ≠ 0 → 0 < B x x
  base : ∀ i, B (simple i) (simple i) = 2

namespace Form
variable (P : Form I)

def Root (x : Vector I) : Prop := P.B x x = 2

theorem root (i : I) : P.Root (simple i) := P.base i

theorem neg {x : Vector I} (h : P.Root x) : P.Root (-x) := by
  unfold Root
  rw [map_neg,map_neg P.B,AddMonoidHom.neg_apply,neg_neg]
  exact h

theorem radical [Finite I] {x : Vector I} (h : ∀ i, P.B (simple i) x = 0) : x = 0 := by
  by_contra t
  letI := Fintype.ofFinite I
  have g := congrArg (P.B x) (expand x)
  rw [map_sum] at g
  have u : P.B x x = 0 := by
    rw [←g]
    apply sum_eq_zero
    intro i _
    rw [map_zsmul,P.symm,h,smul_zero]
  exact (P.positive x t).ne u.symm

variable {x y : Vector I}

theorem distance (b : P.Root x) (c : P.Root y) :
    P.B (x-y) (x-y) = 4 - 2 * P.B x y := by
  unfold Root at b c
  rw [map_sub,map_sub P.B,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,b,c,P.symm y x]
  ring

theorem strict (b : P.Root x) (c : P.Root y) (n : x ≠ y) : P.B x y ≤ 1 := by
  have k := P.positive (x-y) (sub_ne_zero.mpr n)
  rw [P.distance b c] at k
  omega

theorem weak (b : P.Root x) (c : P.Root y) : P.B x y ≤ 2 := by
  by_cases h : x = y
  · subst y; exact le_of_eq b
  exact (P.strict b c h).trans (by decide)

theorem subtract (b : P.Root x) (c : P.Root y) (h : P.B x y = 1) : P.Root (x-y) := by
  rw [Root,P.distance b c,h]
  decide

instance [Finite I] : Finite {x // P.Root x} := by
  let f : {x // P.Root x} → I → Set.Icc (-2 : ℤ) 2 :=
    fun x i => ⟨P.B (simple i) x.val, by
      have a := P.weak (P.root i) x.property
      have b := P.weak (P.root i) (P.neg x.property)
      rw [map_neg] at b
      exact ⟨by omega,a⟩⟩
  apply Finite.of_injective f
  intro x y e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply P.radical
  intro i
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (congrFun e i)

end Form

end QIso.Supplement.SimplyLaced
