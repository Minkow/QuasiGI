import Supplement.Unital.Fibre
import Supplement.Unital.Bracket

/-!
# The derived subgroup of the unitary translation group

On the residual line there is a nonscalar translation. Taking
its commutators realizes every long root.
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
local notation "Z₀" => MonoidHom.ker (projection A.pair)

theorem scalar_central : Z₀ ≤ center U := A.rootData.scalar_central

theorem comm_mem (g h : U) : ⁅g,h⁆ ∈ Z₀ := A.rootData.comm_mem g h

theorem commutators (z : U) (m : z ∈ Z₀) :
    ∃ g h : U, ⁅g,h⁆ = z := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp (by rw [A.rest]; exact Nat.zero_lt_one)
  obtain ⟨u,n⟩ := exists_ne (0 : R)
  obtain ⟨h,k⟩ := A.onto u
  obtain ⟨g,b⟩ := A.rootData.comm_onto (g := h) (fun v => n (k.symm.trans ((A.rootData.zero_iff _).mp v))) z m
  exact ⟨g,h,b⟩

end Frame
end QIso.Supplement.Unital
