import Supplement.Unital.Dilation

/-!
# The degree of a faithful action of a projective unitary three-space

The r minus one conjugate central characters require at least r points
each, counting entire translation orbits. This gives a bound for every
faithful action of the projective image.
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

theorem pairing : Pairing Z₀ := by
  refine ⟨A.scalar_central,A.comm_mem,?_⟩
  intro g m z h
  exact A.comm_onto m z h

omit [Finite K] in
theorem two : Index.Two Z₀ := by
  intro g h
  apply Subgroup.mem_center_iff.mpr
  intro k
  exact Subtype.ext (Subgroup.mem_center_iff.mp (A.scalar_central ⁅g,h⁆.property) _)

open MulAction
variable {X : Type w} [Finite X]

theorem moving [MulAction D X] (x : X) (m : stabilizer Z₀ x ≠ ⊤) :
    (width O - 1)*width O ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  obtain ⟨Z,_,_,c,χ,n⟩ := Index.find A.two x m
  choose g f h k using A.dilations
  let l (d : F) := χ.val.comp (f d)
  have i : Function.Injective l := fun a b u => A.distinct (k a) (k b) n u
  have b (d : F) : l d ≠ 1 := by
    have j : Function.Injective (f d) := by
      intro y z r
      have w : (f d y).val.val = (f d z).val.val := congrArg (fun a : Z₀ => a.val.val) r
      rw [h,h] at w
      exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel w)))
    have s := (Finite.injective_iff_surjective.mp j)
    intro v
    apply n
    apply MonoidHom.ext
    intro z
    obtain ⟨y,rfl⟩ := s z
    exact DFunLike.congr_fun v y
  have support (d : F) : ∃ y : X, (stabilizer U y).subgroupOf Z₀ ≤ (l d).ker := by
    obtain ⟨y,p⟩ := χ.property
    refine ⟨(g d)⁻¹ • y,?_⟩
    intro z r
    change z.val.val • (g d)⁻¹ • y = (g d)⁻¹ • y at r
    apply p (show f d z ∈ stabilizer Z₀ y from ?_)
    change (f d z).val.val • y = y
    rw [h,mul_smul,mul_smul,r,smul_inv_smul]
  have q : Nat.card U = width O ^ 3 := by
    rw [A.translations_order,A.square,pow_succ _ 2]
  have t := A.pairing.total q A.scalar_order c l i b support
  have w := RankOne.width_bound O
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (by omega : width O - 1 ≤ Nat.card (fixedUnits O.s))).trans t

variable (e : T ≃* Projectivization (fullGroup O))

include A e in
theorem degree (ρ : T →* Equiv.Perm X) (i : Function.Injective ρ) :
    (width O - 1)*width O ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  letI := MulAction.compHom X (ρ.comp (π e))
  have l : 1 < Nat.card Z₀ := by rw [A.scalar_order]; exact A.minimum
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
  exact A.moving x (fun h => b (show z ∈ stabilizer Z₀ x from h.ge (Subgroup.mem_top z)))

end Frame
end QIso.Supplement.Unital
