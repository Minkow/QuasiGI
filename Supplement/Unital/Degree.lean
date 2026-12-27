import Supplement.Unital.Moving
import Supplement.Unital.Sylow

/-!
# The degree of a faithful action of a projective unitary three-space

The conjugate central characters and the trivial one require at
least r points each. Counting entire translation orbits gives a
quadratic bound for every faithful action of the projective image.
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

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O
local notation "Z₀" => MonoidHom.ker (projection A.pair)
local notation "F" => fixedUnits O.s

open MulAction
variable {X : Type w} [Finite X]

variable (e : T ≃* Projectivization (fullGroup O))

include A e in
theorem degree (ρ : T →* Equiv.Perm X) (i : Function.Injective ρ) :
    width O ^ 2 ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  letI := MulAction.compHom X (ρ.comp (π e))
  have l : 1 < Nat.card Z₀ := by
    have b : Nat.card Z₀ = width O := A.rootData.scalar_order
    rw [b]
    exact A.minimum
  letI : Nontrivial Z₀ := Finite.one_lt_card_iff_nontrivial.mp l
  obtain ⟨z,n⟩ := exists_ne (1 : Z₀)
  have w : ∃ x : X, z • x ≠ x := by
    by_contra! m
    apply n
    apply Subtype.ext
    apply A.injective e
    apply i
    rw [Subgroup.coe_one,map_one,map_one]
    exact Equiv.ext m
  obtain ⟨x,b⟩ := w
  have s : Nat.card K ^ finrank K R = width O ^ 2 := by rw [A.rest,pow_one,A.square]
  rw [sq]
  exact A.rootData.moving s x (fun h => b (show z ∈ stabilizer Z₀ x from h.ge (Subgroup.mem_top z)))

end Frame
end QIso.Supplement.Unital
