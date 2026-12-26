import Supplement.Unital.Opposite
import Supplement.Unital.Cyclic

/-!
# The stabilizer of two opposite points is cyclic

Lift a pointwise stabilizer element to the derived group. The two
lines determine the first two weights and the determinant determines
the action on the remaining line.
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

variable (e : T ≃* Projectivization (fullGroup O)) (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "X" => A.sylow e p
local notation "Y" => A.opposite e p

theorem orbit [Finite T] : moves X Y := by
  intro Z h
  obtain ⟨g,t⟩ := A.transitive e p Z h
  exact ⟨_,⟨_,g.property,rfl⟩,t⟩

theorem diagonal_mem {a : K} {g : D} (u : RankOne.Weights P₀ g.val a) :
    π e g ∈ diagonal X Y :=
  ⟨(A.fixes_iff e p g).mpr ⟨_,u.left⟩,(A.right_iff e p g).mpr ⟨_,u.right⟩⟩

def matrix (x : RankOne.torus P₀) : D :=
  ⟨x.val.2,(show RankOne.Weights P₀ x.val.2 (x.val.1 : K) from x.property).mem⟩

def toDiagonal : RankOne.torus P₀ →* diagonal X Y where
  toFun x := by
    have u : RankOne.Weights P₀ x.val.2 (x.val.1 : K) := x.property
    exact ⟨π e ⟨x.val.2,u.mem⟩,A.diagonal_mem e p u⟩
  map_one' := Subtype.ext (map_one (π e))
  map_mul' x y := Subtype.ext (map_mul (π e) (A.matrix x) (A.matrix y))

theorem diagonal_onto : Function.Surjective (A.toDiagonal e p) := by
  rintro ⟨t,b⟩
  obtain ⟨g,rfl⟩ := π_onto e t
  obtain ⟨a,v⟩ := (A.fixes_iff e p g).mp b.1
  obtain ⟨c,w⟩ := (A.right_iff e p g).mp b.2
  have u := RankOne.weights (P := P₀) g.property v w
  exact ⟨⟨(Units.mk0 a u.nz,g.val),u⟩,rfl⟩

theorem cyclic : IsCyclic (diagonal X Y) := by
  letI := RankOne.cyclic P₀ A.dim
  exact isCyclic_of_surjective _ (A.diagonal_onto e p)

theorem diagonal_order : Nat.card (diagonal X Y) ≤ Nat.card K - 1 := by
  letI := Implementer.finiteLinear K V
  have b := Nat.card_le_card_of_injective _ (RankOne.torus_injective P₀ A.dim)
  rw [Nat.card_units] at b
  exact (Nat.card_le_card_of_surjective _ (A.diagonal_onto e p)).trans b

end Frame
end QIso.Supplement.Unital
