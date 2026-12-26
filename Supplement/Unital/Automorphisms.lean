import Supplement.Unital.Linear
import Supplement.Unital.Rigidity

/-!
# Outer automorphisms in dimension three

Centralizing the two-line stabilizer determines a scalar on the
residual line. The norm-one diagonal detects any remaining error.
The stabilizer of the ordered pair is thus metabelian.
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
local notation "Z₀" => MonoidHom.ker (projection A.pair)
local notation "C₀" => fixers (A.sylow e p) (A.opposite e p)

variable [Finite T] [IsSimpleGroup T]

theorem equal (r : 3 ≤ width O) {a b : C₀}
    (k : ∀ g : U, param P₀ (A.lift e p a g) = param P₀ (A.lift e p b g)) : a = b := by
  obtain ⟨f,d,w,t,n,l,s⟩ := A.norm_one r
  have v (g : U) : ∃ x : U, projection P₀ (A.rescale w x * x⁻¹) = projection P₀ g := by
    obtain ⟨x,h⟩ := A.onto ((t-1)⁻¹ • param P₀ g)
    refine ⟨x,?_⟩
    rw [map_mul,map_inv]
    have u : param P₀ (A.rescale w x) + -param P₀ x = param P₀ g := by
      rw [←sub_eq_add_neg,s,show t • param P₀ x - param P₀ x = (t-1) • param P₀ x by
        rw [sub_smul,one_smul],h,smul_inv_smul₀ (sub_ne_zero.mpr l)]
    exact congrArg Multiplicative.ofAdd u
  have j := rigid (projection P₀) A.scalar_central A.commutators
    (A.rescale w) (A.norm_fixes w n) v (A.lift e p a) (A.lift e p b)
    (A.commutes e p a w) (A.commutes e p b w)
    (fun g => congrArg Multiplicative.ofAdd (k g))
  apply Subtype.ext
  apply pair_eq (A.different e p) (A.orbit e p)
  intro x m
  obtain ⟨u,rfl⟩ := (show x ∈ (A.embed e).range by rw [A.range]; exact m)
  rw [←A.lift_spec,←A.lift_spec,j]

theorem abelian (r : 3 ≤ width O) (a b : C₀) : a*b = b*a := by
  obtain ⟨x,h⟩ := A.scalar_map e p r a
  obtain ⟨y,k⟩ := A.scalar_map e p r b
  apply A.equal e p r
  intro g
  rw [A.lift_mul,A.lift_mul,h,k,k,h,smul_comm]

theorem few (r : 3 ≤ width O) : Nat.card C₀ ≤ Nat.card K := by
  choose f h using A.scalar_map e p r
  apply Nat.card_le_card_of_injective f
  intro a b k
  apply A.equal e p r
  intro g
  rw [h,h,k]

include A e p in
theorem outer (na : Diagonal.Nonabelian T) : IsSolvable (Factors.Out T) := by
  letI := A.cyclic e p
  letI := solvable_pair (A.abelian e p (A.large e na))
  exact to_outer (A.different e p) (A.orbit e p)

include A e p in
theorem count (na : Diagonal.Nonabelian T) :
    Nat.card (MulAut T) ≤ (1 + width O^3)^2 * (width O^2 * width O^2) := by
  letI := A.cyclic e p
  have h := pair_bound (A.orbit e p)
  have c := count_fix (P := A.sylow e p) (Q := A.opposite e p)
  have b := c.trans (Nat.mul_le_mul ((A.diagonal_order e p).trans (Nat.sub_le _ _))
    (A.few e p (A.large e na)))
  have v : Nat.card (A.sylow e p).toSubgroup = width O^3 := by
    change Nat.card (A.root e) = _
    rw [A.root_card,A.square,pow_succ _ 2]
  rw [v] at h
  rw [A.square] at b
  exact h.trans (Nat.mul_le_mul_left _ b)

end Frame
end QIso.Supplement.Unital
