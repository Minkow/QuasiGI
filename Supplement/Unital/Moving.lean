import Supplement.Unital.Dilation

/-!
# Faithful actions and the square root of the translation index

If the complementary space has size s squared, the support of a
nonidentity long translation contains at least s times the order of
the scalar subgroup. No transitivity on the point set is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Module Submodule Subgroup Isometry PolarPair SmallRank
open Polar hiding step
open Recognition Trim LowPolar Hyperbolic FullDegree
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type v} [Group T]

namespace RootGroup
variable (A : RootGroup O) [Finite K] [Finite V]

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O
local notation "Z₀" => MonoidHom.ker (projection A.pair)

theorem pairing : Pairing Z₀ := by
  refine ⟨A.scalar_central,A.comm_mem,?_⟩
  intro g m z h
  exact A.comm_onto m z h

open MulAction
variable {X : Type w} [Finite X]

theorem moving [MulAction D X] {s : ℕ} (v : Nat.card K ^ finrank K R = s^2)
    (x : X) (m : stabilizer Z₀ x ≠ ⊤) :
    width O*s ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  have q : Nat.card U = Nat.card Z₀ * s^2 := by
    rw [A.translations_order,A.scalar_order,v,mul_comm]
  have u : ∃ z : Z₀, z • x ≠ x := by
    by_contra! b
    exact m (top_unique fun z _ => b z)
  obtain ⟨z,n⟩ := u
  have b : z ≠ 1 := by rintro rfl; exact n (one_smul _ _)
  rw [←A.scalar_order]
  apply A.pairing.degree q.ge n
  intro w t
  obtain ⟨g,l⟩ := A.dilations b t
  refine ⟨toPerm g,fun y => ?_⟩
  change g • z.val.val • y = w.val.val • g • y
  rw [l,mul_smul,mul_smul,inv_smul_smul]

end RootGroup
end QIso.Supplement.Unital
