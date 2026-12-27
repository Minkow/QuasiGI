import Supplement.Unital.Bracket
import Supplement.Unital.Support

/-!
# Scalar dilations on the long translations

The quotient of two nonzero long parameters is a fixed scalar.
Writing it as a norm puts every nonidentity long translation
on the given line into one conjugacy class.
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

open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O
local notation "Z₀" => MonoidHom.ker (projection A.pair)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000

omit [Finite K] in
theorem parameter {z : Z₀} (b : z ≠ 1) :
    ∃ t : K, t ≠ 0 ∧ PolarPair.Admits O t ∧ Long O A.pair.u t z.val.val.val := by
  obtain ⟨t,l⟩ := (A.long_iff z.val).mp z.property
  refine ⟨t,?_,l.admits (singular_u P₀) (nz_u P₀) (Recognition.inside O z.val.val.property),l⟩
  rintro rfl
  apply b
  exact Subtype.ext (Subtype.ext (Subtype.ext
    (LinearEquiv.ext fun v => (l v).trans (zero_long O A.pair.u v).symm)))

theorem dilations {z w : Z₀} (b : z ≠ 1) (c : w ≠ 1) :
    ∃ g : D, w.val.val = g*z.val.val*g⁻¹ := by
  obtain ⟨t,n,p,l⟩ := A.parameter b
  obtain ⟨s,m,k,h⟩ := A.parameter c
  obtain ⟨a,u,e⟩ := norm_onto A.twist (div_ne_zero m n) (RankOne.ratio p k)
  obtain ⟨g,r,j⟩ := A.scale a u
  refine ⟨⟨g,r⟩,?_⟩
  have y := l.conj (Recognition.inside O r)
  rw [j] at y
  have v := y.scale
  rw [mul_assoc,e,mul_div_cancel₀ _ n] at v
  exact Subtype.ext (LinearEquiv.ext fun x => (h x).trans (v x).symm)

end RootGroup
end QIso.Supplement.Unital
