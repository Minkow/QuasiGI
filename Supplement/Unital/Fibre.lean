import Supplement.Unital.Pair
import Supplement.SmallDegree.Projection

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

theorem translations_order : Nat.card U = Nat.card K * width O := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  have f : Function.Surjective (projection P₀) := by
    intro z
    obtain ⟨g,m⟩ := A.onto z.toAdd
    exact ⟨g,congrArg Multiplicative.ofAdd m⟩
  rw [←Subgroup.card_mul_index (projection P₀).ker,A.scalar_order,index_ker,
    MonoidHom.range_eq_top.mpr f,Subgroup.card_top,
    Nat.card_congr (Multiplicative.toAdd (α := R)),
    Module.natCard_eq_pow_finrank (K := K) (V := R),A.rest,pow_one,mul_comm]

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
