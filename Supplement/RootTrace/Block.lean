import Supplement.HexagonDegree.Trace

/-!
# Additive coordinates inside a possibly nonabelian group

A pair of commuting additive images gives a multiplicative
map from their direct product. The same construction can be
iterated without assuming injectivity of the block.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable {X Y : Type v} [AddMonoid X] [AddMonoid Y]

def SumLaw (f : X → G) := ∀ x y, f (x+y) = f x * f y

namespace SumLaw
variable {f : X → G} {g : Y → G}

theorem zero (a : SumLaw f) : f 0 = 1 := by
  have e := a 0 0
  rw [zero_add] at e
  exact (mul_left_cancel (e.symm.trans (mul_one (f 0)).symm))

theorem pair (a : SumLaw f) (b : SumLaw g) (c : ∀ x y, Commute (f x) (g y)) :
    SumLaw (fun t : X × Y => f t.1 * g t.2) := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  change f (x+z) * g (y+w) = f x * g y * (f z * g w)
  rw [a x z,b y w,mul_assoc,mul_assoc,←mul_assoc (f z),←mul_assoc (g y),(c z y).eq]

def block (a : SumLaw f) : Multiplicative X →* G :=
  MonoidHom.mk' (fun x => f x.toAdd) (fun _ _ => a _ _)

theorem conj {s x y : G} (h : ⁅s,x⁆ = y) (c : Commute x y) :
    MulAut.conj s x = x * y := by
  rw [c.eq,←h,commutatorElement_def,inv_mul_cancel_right]
  rfl

end SumLaw

end QIso.Supplement.Hexagon
