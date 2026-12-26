import Supplement.Unital.Normalizer

/-!
# The permutation action on Sylow subgroups

The opposite endpoint and the translations at the first endpoint
reach all remaining Sylow subgroups.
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

def flip : D := ⟨A.exchange.choose,A.exchange.choose_spec.1⟩

theorem flip_left : A.flip.val A.pair.u = A.pair.v := A.exchange.choose_spec.2

def opposite : Sylow p T := π e A.flip • X
local notation "Y" => A.opposite e p

theorem different : Y ≠ X := by
  intro k
  obtain ⟨a,l⟩ := (A.fixes_iff e p A.flip).mp k
  rw [A.flip_left] at l
  have v := A.pair.vu
  rw [l,O.B.scale_left,A.pair.uu,mul_zero] at v
  exact zero_ne_one v

theorem right_iff (g : D) :
    π e g • Y = Y ↔ ∃ a : K, g.val A.pair.v = a • A.pair.v := by
  rw [opposite,←inv_smul_eq_iff,←mul_smul,←mul_smul,←map_inv,←map_mul,←map_mul,A.fixes_iff]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,LinearEquiv.mul_apply,A.flip_left]
  apply exists_congr
  intro a
  change A.flip.val.symm _ = _ ↔ _
  rw [LinearEquiv.symm_apply_eq,map_smul,A.flip_left]

theorem transitive [Finite T] (Z : Sylow p T) (h : Z ≠ X) :
    ∃ g : U, A.embed e g • Y = Z := by
  obtain ⟨b,rfl⟩ := MulAction.exists_smul_eq T (A.sylow e p) Z
  obtain ⟨f,rfl⟩ := π_onto e b
  let x := f.val A.pair.u
  have s : Singular O x := (singular_u P₀).image (Recognition.inside O f.property)
  have n : O.B x A.pair.u ≠ 0 := fun m => h ((A.fixes_iff e p f).mpr (A.aligned s m))
  let c := O.B.σ.symm (O.B x A.pair.u)⁻¹
  have l : O.B (c • x) A.pair.u = 1 := by
    rw [O.B.scale_left,show O.B.σ c = _ from O.B.σ.apply_symm_apply _,inv_mul_cancel₀ n]
  obtain ⟨g,w⟩ := A.regular ⟨_,s.scale c,l⟩
  let a : D := ⟨g.val,g.property.1⟩
  refine ⟨⟨a,(A.mem_iff _).mpr g.property.2⟩,?_⟩
  change π e a • π e A.flip • X = _
  rw [←mul_smul,←map_mul]
  apply A.same e p (a := c)
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,A.flip_left]
  exact w

end Frame
end QIso.Supplement.Unital
