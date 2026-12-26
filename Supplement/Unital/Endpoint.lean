import Supplement.Unital.Fibre

/-!
# The endpoint of a long translation

In dimension three the only singular line perpendicular to a
singular line is the line itself. In particular a central element
fixes both distinguished lines, even over the smallest field.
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

omit [Finite K] in
theorem aligned {y : V} (s : Singular O y) (p : O.B y A.pair.u = 0) :
    ∃ c : K, y = c • A.pair.u := by
  have l := O.B.flip_zero p
  have w : A.pair.project y = 0 := by
    by_contra n
    exact PolarIndex.regular A.pair.residual A.rest n
      ((A.pair.restrict_form _ _ l l).trans s.1)
  have h := A.pair.focus y l
  rw [A.pair.part.apply] at h
  change O.B A.pair.v y • A.pair.u + (0:K) • A.pair.v + (A.pair.project y).val = y at h
  rw [w,Submodule.coe_zero,zero_smul,add_zero,add_zero] at h
  exact ⟨_,h.symm⟩

omit [Finite K] in
theorem endpoint {y : V} {a t : K} {g : V ≃ₗ[K] V}
    (s : Singular O y) (l : Long O y t g) (n : t ≠ 0)
    (h : g A.pair.u = a • A.pair.u) : ∃ c : K, y = c • A.pair.u := by
  apply A.aligned s
  by_contra b
  have v := (l A.pair.u).symm.trans h
  have w := congrArg (O.B A.pair.u) v
  rw [O.B.add,O.B.scale,O.B.scale,A.pair.uu,zero_add,mul_zero] at w
  exact mul_ne_zero (mul_ne_zero n b) (fun d => b (O.B.flip_zero d)) w

theorem central_left {g : D} (h : g ∈ center D) :
    ∃ a : K, g.val A.pair.u = a • A.pair.u := by
  obtain ⟨t,n,m⟩ := RankOne.direction P₀ (Or.inl A.twist)
  obtain ⟨l,k⟩ := A.long_exists m
  have q := Recognition.inside O g.property
  apply A.endpoint ((singular_u P₀).image q) (k.conj q) n (a := 1)
  have b : g.val * l.val.val * g.val⁻¹ = l.val.val := by
    have v : l.val * g = g * l.val := Subgroup.mem_center_iff.mp h _
    exact congrArg (fun z : D => z.val) (show g*l.val*g⁻¹ = l.val by rw [←v,mul_inv_cancel_right])
  rw [b,A.fixes l.property,one_smul]

theorem central_right {g : D} (h : g ∈ center D) :
    ∃ a : K, g.val A.pair.v = a • A.pair.v := by
  obtain ⟨f,m,u⟩ := A.exchange
  obtain ⟨a,k⟩ := A.central_left h
  have c : f * g.val = g.val * f := congrArg (fun z : D => z.val)
    (Subgroup.mem_center_iff.mp h ⟨f,m⟩)
  refine ⟨a,?_⟩
  rw [←u,←LinearEquiv.mul_apply,←c,LinearEquiv.mul_apply,k,map_smul]

theorem central_free {g : D} (m : g ∈ U) (h : g ∈ center D) : g = 1 := by
  obtain ⟨a,c⟩ := A.central_right h
  have l := (Recognition.inside O g.property).1 A.pair.v A.pair.u
  rw [A.fixes m,c,O.B.scale_left,A.pair.vu,mul_one] at l
  have p : a = 1 := O.B.σ.injective (l.trans (map_one _).symm)
  rw [p,one_smul] at c
  exact Subtype.ext (RankOne.line P₀ A.dim ⟨⟨g.property,A.fixes m⟩,g.property,c⟩)

end Frame
end QIso.Supplement.Unital
