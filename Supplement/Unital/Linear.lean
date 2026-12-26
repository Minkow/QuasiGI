import Supplement.Unital.Lift

/-!
# An additive map commuting with the diagonal is scalar

Fixed-field weights and one nonfixed weight span the matrix field.
Products of translations implement sums of parameters, so one
nonzero vector determines the induced map on the residual line.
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

theorem fixed_scalar (b : C₀) (u : U) {a : K} (h : O.s.σ a = a) :
    ∃ v : U, param P₀ v = a • param P₀ u ∧
      param P₀ (A.lift e p b v) = a • param P₀ (A.lift e p b u) := by
  by_cases n : a = 0
  · exact ⟨1,by rw [n,zero_smul,param_zero],by rw [map_one,n,zero_smul,param_zero]⟩
  obtain ⟨g,w,c,k,s⟩ := A.weights n
  rw [h,mul_inv_cancel₀ n,one_mul] at k
  rw [h,←k,mul_one] at s
  exact ⟨_,s u,by rw [A.commutes,s]⟩

theorem linear (r : 3 ≤ width O) (b : C₀) (u : U) (a : K) :
    ∃ v : U, param P₀ v = a • param P₀ u ∧
      param P₀ (A.lift e p b v) = a • param P₀ (A.lift e p b u) := by
  obtain ⟨g,d,w,t,n,s⟩ := A.cube_weight r
  obtain ⟨x,y,f,h,k⟩ := RankOne.decompose O.s.invol n a
  obtain ⟨j,v,l⟩ := A.fixed_scalar e p b u f
  obtain ⟨m,z,i⟩ := A.fixed_scalar e p b (A.rescale w u) h
  refine ⟨j*m,?_,?_⟩
  · rw [param_add,v,z,s,smul_smul,←add_smul,k]
  rw [map_mul,param_add,l,i,A.commutes,s,smul_smul,←add_smul,k]

theorem scalar_map (r : 3 ≤ width O) (b : C₀) :
    ∃ t : K, ∀ g : U, param P₀ (A.lift e p b g) = t • param P₀ g := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp (by rw [A.rest]; exact Nat.zero_lt_one)
  obtain ⟨z,n⟩ := exists_ne (0 : R)
  have l (y : R) : ∃ c : K, c • z = y := by
    apply Submodule.mem_span_singleton.mp
    rw [(finrank_eq_one_iff_of_nonzero z n).mp A.rest]
    exact Submodule.mem_top
  obtain ⟨u,k⟩ := A.onto z
  obtain ⟨t,h⟩ := l (param P₀ (A.lift e p b u))
  refine ⟨t,fun g => ?_⟩
  obtain ⟨a,m⟩ := l (param P₀ g)
  obtain ⟨v,j,i⟩ := A.linear e p r b u a
  rw [k,m] at j
  rw [A.respects e p b j.symm,i,←h,←m,smul_comm]

end Frame
end QIso.Supplement.Unital
