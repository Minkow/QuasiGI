import Supplement.PairedForms.Blocks

/-!
# Dual parameters for an involutory trace pairing

For a moved element a put d = a − σ(a). The lists (1,a)
and (a/d,−1/d) are dual for (x,y) ↦ xσ(y) + σ(x)y.
Only d is inverted. In particular, there is no division by two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PairedForms
open Multiplicative Fusion
universe v u w t
variable {G F : Type v} [Group G] [Field F] {I : Type u} {J : Type w}
  {L : Multiplicative F →* G}

structure Involution (F K : Type v) [Field F] [Field K] where
  base : F →+* K
  σ : K ≃+* K
  twice : Function.Involutive σ
  fixed : ∀ x, σ (base x) = base x
  moves : ∃ x, σ x ≠ x

namespace Involution
variable {K : Type v} [Field K] (T : Involution F K)

def form (x y : K) := x * T.σ y + T.σ x * y

theorem bilinear (x y : K) (a b : F) :
    T.form (x*T.base a) (y*T.base b) = T.form x y * T.base (a*b) := by
  rw [form,form,map_mul,map_mul,map_mul,T.fixed,T.fixed]
  ring

def a := T.moves.choose

def d := T.a - T.σ T.a

theorem nonzero : T.d ≠ 0 := sub_ne_zero.mpr (Ne.symm T.moves.choose_spec)

theorem opposite : T.σ T.d = -T.d := by
  rw [d,map_sub,T.twice,neg_sub]

def u : Bool → K
  | false => 1
  | true => T.a

def v : Bool → K
  | false => T.a/T.d
  | true => -(T.d⁻¹)

theorem dual (i j : Bool) : T.form (T.u i) (T.v j) = if i = j then 1 else 0 := by
  have h := T.nonzero
  have e : T.a - T.σ T.a = T.d := rfl
  cases i <;> cases j <;>
    simp only [form,u,v,map_one,map_div₀,map_neg,map_inv₀,T.opposite,one_mul,
      Bool.false_eq_true,Bool.true_eq_false,if_true,if_false]
  · rw [div_neg,←sub_eq_neg_add,←sub_div,e,div_self h]
  · rw [inv_neg,neg_neg,add_neg_cancel]
  · field_simp
    ring
  rw [inv_neg,neg_neg,mul_neg,←sub_eq_add_neg,←sub_mul,e,mul_inv_cancel₀ h]

def X (i : Bool) (t : F) := T.u i * T.base t
def Y (i : Bool) (t : F) := T.v i * T.base t

theorem same (i : Bool) (t s : F) : T.form (T.X i t) (T.Y i s) = T.base (t*s) := by
  rw [X,Y,bilinear,dual,if_pos rfl,one_mul]

theorem off {i j : Bool} (n : i ≠ j) (t s : F) :
    T.form (T.X i t) (T.Y j s) = T.base 0 := by
  rw [X,Y,bilinear,dual,if_neg n,zero_mul,map_zero]

end Involution

end QIso.Supplement.PairedForms
