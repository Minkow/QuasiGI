import Supplement.Unital.Sylow

/-!
# The normalizer of the projected Sylow subgroup

The line can be recovered downstairs. A lift of an element of the
projected root group differs from a translation by a central element.
Test this on a conjugate of one nontrivial long translation.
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

variable (e : T ≃* Projectivization (fullGroup O))

theorem stabilizes {g : D} (m : π e g ∈ A.root e) :
    ∃ c : K, g.val A.pair.u = c • A.pair.u := by
  obtain ⟨u,b,r⟩ := Subgroup.mem_map.mp m
  have k : π e (g*u⁻¹) = 1 := by rw [map_mul,map_inv,r,mul_inv_cancel]
  obtain ⟨c,h⟩ := A.central_left (π_central e k)
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,A.fixes ((FullDegree.group P₀).inv_mem b)] at h
  exact ⟨c,h⟩

theorem normalizes {g : D} {a : K} (m : g.val A.pair.u = a • A.pair.u) :
    g ∈ (FullDegree.group P₀).normalizer := by
  have n : a ≠ 0 := by
    intro b
    rw [b,zero_smul] at m
    exact (g.val.map_ne_zero_iff.mpr (nz_u P₀)) m
  apply Subgroup.mem_normalizer_iff''.mpr
  intro h
  rw [A.mem_iff,A.mem_iff,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
    LinearEquiv.mul_apply,LinearEquiv.mul_apply,m,map_smul]
  change _ ↔ g.val.symm _ = _
  rw [LinearEquiv.symm_apply_eq,m,smul_right_inj n]

variable (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "X" => A.sylow e p

theorem fixes_iff (g : D) :
    π e g • X = X ↔ ∃ a : K, g.val A.pair.u = a • A.pair.u := by
  rw [Sylow.smul_eq_iff_mem_normalizer]
  change π e g ∈ (A.root e).normalizer ↔ _
  constructor
  · intro b
    obtain ⟨t,n,m⟩ := RankOne.direction P₀ (Or.inl A.twist)
    obtain ⟨l,h⟩ := A.long_exists m
    have w : π e (g*l.val*g⁻¹) ∈ A.root e := by
      rw [map_mul,map_mul,map_inv]
      exact (Subgroup.mem_normalizer_iff.mp b _).mp ⟨_,l.property,rfl⟩
    obtain ⟨c,d⟩ := A.stabilizes e w
    have v := Recognition.inside O g.property
    exact A.endpoint ((singular_u P₀).image v) (h.conj v) n d
  rintro ⟨a,b⟩
  exact (FullDegree.group P₀).le_normalizer_map (π e) ⟨_,A.normalizes b,rfl⟩

theorem same {f g : D} {a : K} (m : f.val A.pair.u = a • g.val A.pair.u) :
    π e f • X = π e g • X := by
  rw [←inv_smul_eq_iff,←mul_smul,←map_inv,←map_mul,A.fixes_iff]
  exact ⟨a,g.val.symm_apply_eq.mpr (m.trans (map_smul g.val _ _).symm)⟩

end Frame
end QIso.Supplement.Unital
