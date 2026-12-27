import Supplement.QuadraticLabels.Single

/-!
# Generating the label group inside the ambient group

Pairwise commutation and exponent two are tested only on the
generating set. The resulting additive group is a binary vector
space. It need not carry scalars from the parameter field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

structure Block (G : Type v) [Group G] where
  generators : Set G
  abelian : ∀ x ∈ generators, ∀ y ∈ generators, x * y = y * x
  binary : ∀ x ∈ generators, x * x = 1

namespace Block
variable (B : Block G)

abbrev group := closure B.generators

theorem commutes {x y : G} (h : x ∈ B.group) (k : y ∈ B.group) : Commute x y := by
  letI := closureCommGroupOfComm B.abelian
  exact congrArg Subtype.val (mul_comm (⟨x,h⟩ : B.group) ⟨y,k⟩)

theorem twice {x : G} (h : x ∈ B.group) : x*x = 1 := by
  induction h using closure_induction with
  | mem x e => exact B.binary x e
  | one => exact one_mul _
  | mul x y m n a b =>
    rw [mul_assoc,(B.commutes n m).left_comm,←mul_assoc,a,b,one_mul]
  | inv x _ h => rw [←mul_inv_rev,h,inv_one]

def Space := Additive B.group

instance additive : AddCommGroup B.Space :=
  letI := closureCommGroupOfComm B.abelian
  inferInstanceAs (AddCommGroup (Additive B.group))

instance finite [Finite G] : Finite B.Space := inferInstanceAs (Finite (Additive B.group))

def includeMap : Multiplicative B.Space →* G := B.group.subtype

def point (b : B.Space) : G := B.includeMap (ofAdd b)

theorem faithful : Function.Injective B.point := fun _ _ e => Subtype.ext e

theorem point_add (x y : B.Space) : B.point (x+y) = B.point x * B.point y :=
  map_mul B.includeMap (ofAdd x) (ofAdd y)

theorem point_zero : B.point 0 = 1 := map_one B.includeMap

instance prime : Module (ZMod 2) B.Space := by
  apply AddCommGroup.zmodModule
  intro b
  rw [two_nsmul]
  apply B.faithful
  rw [B.point_add,B.point_zero]
  exact B.twice (show B.point b ∈ B.group from (ofAdd b : B.group).property)

end Block

end QIso.Supplement.CentralCoordinates
