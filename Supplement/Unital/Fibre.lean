import Supplement.Unital.Pair
import Supplement.Unital.Root

/-!
# The translation group in a unitary three-space

The projection is onto the residual line. Its kernel is exactly the
long translations, so the group exhausts the vector stabilizer.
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

namespace Frame
variable (A : Frame O) [Finite K] [Finite V]

open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O

def rootData : RootGroup O := ⟨A.pair,A.parameters,A.twist,A.scale⟩

theorem onto (z : R) : ∃ g : U, param P₀ g = z :=
  A.rootData.onto z

theorem long_iff (g : U) :
    g ∈ (projection P₀).ker ↔ ∃ t, Long O A.pair.u t g.val.val :=
  A.rootData.long_iff g

theorem long_exists {t : K} (m : PolarPair.Admits O t) :
    ∃ g : U, Long O A.pair.u t g.val.val :=
  A.rootData.long_exists m

theorem translations_order : Nat.card U = Nat.card K * width O := by
  have h := A.rootData.translations_order
  change Nat.card U = Nat.card K ^ finrank K R * width O at h
  rwa [A.rest,pow_one] at h

omit [Finite K] in
theorem fixes {g : D} (m : g ∈ U) : g.val A.pair.u = A.pair.u := by
  obtain ⟨z,t,h⟩ := m
  exact h.fixes A.pair.uu (O.B.flip_zero (left P₀ z))

theorem mem_iff (g : D) : g ∈ U ↔ g.val A.pair.u = A.pair.u := by
  refine ⟨A.fixes,fun m => ?_⟩
  letI := Implementer.finiteLinear K V
  let i (a : U) : RankOne.point P₀ := ⟨a.val.val,a.val.property,A.fixes a.property⟩
  have b : Function.Bijective i := (Nat.bijective_iff_injective_and_card i).mpr
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : RankOne.point P₀ => z.val) h)),
      A.translations_order.trans A.root_order.symm⟩
  obtain ⟨a,h⟩ := b.2 ⟨g.val,g.property,m⟩
  exact (show a.val = g from Subtype.ext (congrArg (fun z : RankOne.point P₀ => z.val) h)) ▸ a.property

end Frame
end QIso.Supplement.Unital
