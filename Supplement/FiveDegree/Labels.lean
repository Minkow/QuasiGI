import Supplement.SmallDegree.Projection
import Supplement.FullDegree.Visible

/-!
# Residual labels over an arbitrary finite field

Fix one nontrivial additive character of the field. At any point
of the permutation action the supported labels form an additive
subgroup. No closure under the full matrix field is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V] {Z : Type u} [CommGroup Z] {f : K → Z}
  (l : AdditiveLabel f)

theorem at_zero (l : AdditiveLabel f) : f 0 = 1 := mul_left_cancel
  (show f 0 * f 0 = f 0 * 1 by rw [←l,zero_add,mul_one])

def weight (z : R) : group P →* Z where
  toFun g := f (O.B z.val (param P g).val)
  map_one' := by rw [param_zero,Submodule.coe_zero,O.B.zero_right,at_zero l]
  map_mul' g h := by rw [param_add,Submodule.coe_add,O.B.add,l]

theorem weight_apply (z : R) (g : group P) (w : R) (t : Param P g.val w) :
    weight P l z g = f (O.B z.val w.val) := by
  rw [←SmallDegree.unique P (spec P g) t]
  rfl

def vanishing (A : Subgroup (group P)) : AddSubgroup R where
  carrier := {z | ∀ g ∈ A, f (O.B z.val (param P g).val) = 1}
  zero_mem' := by
    intro g _
    rw [Submodule.coe_zero,O.B.zero_left,at_zero l]
  add_mem' := by
    intro x y a b g h
    rw [Submodule.coe_add,O.B.add_left,l,a g h,b g h,one_mul]
  neg_mem' := by
    intro x a g h
    have e := l (O.B x.val (param P g).val) (O.B (-x).val (param P g).val)
    rw [←O.B.add_left,←Submodule.coe_add,add_neg_cancel,Submodule.coe_zero,O.B.zero_left,
      at_zero l,a g h,one_mul] at e
    exact e.symm

variable (X : Type w) [MulAction (Recognition.Derived O) X]

def labels : Set R :=
  {z | ∃ x : X, z ∈ vanishing P l (MulAction.stabilizer (group P) x)}

def supported (z : labels P l X) : Support (group P) X Z :=
  ⟨weight P l z.val,by
    obtain ⟨x,h⟩ := z.property
    exact ⟨x,fun g t => MonoidHom.mem_ker.mpr (h g t)⟩⟩

variable [Finite K] [Finite Z]

theorem count_labels (hi : 5 ≤ finrank K V) (n : ∃ a, f a ≠ 1) :
    Nat.card (labels P l X) ≤ Nat.card (Support (group P) X Z) := by
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  apply Nat.card_le_card_of_injective (supported P l X)
  intro y z e
  apply Subtype.ext
  apply FullDegree.separates P.residual l n
  intro w
  obtain ⟨g,h⟩ := exists_param P hi w
  have t : weight P l y.val g = weight P l z.val g :=
    DFunLike.congr_fun (congrArg (fun ψ : Support (group P) X Z => ψ.val) e) g
  rw [weight_apply P l _ g w h,weight_apply P l _ g w h] at t
  exact t

end QIso.Supplement.FiveDegree
