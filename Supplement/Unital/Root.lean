import Supplement.RankOne.Flip
import Supplement.SmallDegree.Projection

/-!
# A root group with a distinguished scalar subgroup

The translation parameter maps onto the entire complement. Each
fibre has size equal to the number of admissible long roots.
The dilation hypothesis concerns only the first endpoint.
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

structure RootGroup (O : Model K V) where
  pair : Pair O
  parameters : RankOne.ParametersAt O
  twist : Twisted O.s
  scale : ∀ a : K, a ≠ 0 → ∃ g ∈ Recognition.Derived O, g pair.u = a • pair.u

namespace RootGroup
variable (A : RootGroup O) [Finite K] [Finite V]

open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O

theorem onto (z : R) : ∃ g : U, param P₀ g = z := by
  obtain ⟨g,h⟩ := arbitrary P₀ A.parameters.size z
  exact ⟨g,SmallDegree.unique P₀ (spec P₀ g) h⟩

omit [Finite K] in
theorem long_iff (g : U) :
    g ∈ (projection P₀).ker ↔ ∃ t, Long O A.pair.u t g.val.val := by
  constructor
  · intro m
    obtain ⟨t,h⟩ := scalar P₀ ⟨g,m⟩
    exact ⟨_,h⟩
  rintro ⟨t,h⟩
  exact MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd
    (SmallDegree.unique P₀ (spec P₀ g) (show Param P₀ g.val 0 from ⟨t,h.slide⟩)))

theorem long_exists {t : K} (m : PolarPair.Admits O t) :
    ∃ g : U, Long O A.pair.u t g.val.val := by
  obtain ⟨g,b,h⟩ := A.parameters.long P₀ t m
  exact ⟨⟨⟨g,b⟩,0,t,h.slide⟩,h⟩

omit [Finite K] [Finite V] in
theorem long_unique {g : V ≃ₗ[K] V} {c d : K}
    (l : Long O A.pair.u c g) (h : Long O A.pair.u d g) : c = d := by
  exact mul_right_cancel₀ (show O.B A.pair.u A.pair.v ≠ 0 by
    rw [A.pair.uv]; exact neg_ne_zero.mpr (eta_ne _))
    (smul_left_injective K (nz_u P₀) (add_left_cancel ((l A.pair.v).symm.trans (h A.pair.v))))

theorem scalar_order : Nat.card (projection P₀).ker = width O := by
  choose t h using scalar P₀
  refine Nat.card_eq_of_bijective t ⟨?_,?_⟩
  · intro x y e
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [h x,h y,e]
  intro x
  obtain ⟨g,b⟩ := A.long_exists (RankOne.to_long x.property)
  let a : (projection P₀).ker := ⟨g,(A.long_iff g).mpr ⟨_,b⟩⟩
  exact ⟨a,Subtype.ext (O.s.σ.injective (A.long_unique (h a) b))⟩

theorem translations_order : Nat.card U = Nat.card K ^ finrank K R * width O := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  have f : Function.Surjective (projection P₀) := by
    intro z
    obtain ⟨g,m⟩ := A.onto z.toAdd
    exact ⟨g,congrArg Multiplicative.ofAdd m⟩
  rw [←Subgroup.card_mul_index (projection P₀).ker,A.scalar_order,index_ker,
    MonoidHom.range_eq_top.mpr f,Subgroup.card_top,
    Nat.card_congr (Multiplicative.toAdd (α := R)),
    Module.natCard_eq_pow_finrank (K := K) (V := R),mul_comm]

omit [Finite K] in
theorem fixes {g : D} (m : g ∈ U) : g.val A.pair.u = A.pair.u := by
  obtain ⟨z,t,h⟩ := m
  exact h.fixes A.pair.uu (O.B.flip_zero (left P₀ z))

end RootGroup
end QIso.Supplement.Unital
