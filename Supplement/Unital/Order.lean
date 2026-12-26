import Supplement.Unital.Frame
import Supplement.FiveDegree.Odd

/-!
# Counting a point stabilizer and the derived group

The vector stabilizer acts regularly on the normalized opposite
vectors. A second orbit count, before quotienting the center,
gives the order of the entire derived group.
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

local notation "P" => A.pair
local notation "D" => Recognition.Derived O

omit [Finite K] in
theorem unique {g h : RankOne.point A.pair} (e : g.val A.pair.v = h.val A.pair.v) : g = h := by
  have k := RankOne.line P A.dim (g := h.val⁻¹ * g.val)
    ⟨(RankOne.point P).mul_mem ((RankOne.point P).inv_mem h.property) g.property,
      (Recognition.Derived O).mul_mem ((Recognition.Derived O).inv_mem h.property.1) g.property.1,h.val.symm_apply_eq.mpr e⟩
  exact Subtype.ext (inv_mul_eq_one.mp k).symm

theorem regular : ∀ x : UnitVectors O A.pair.u, ∃ g : RankOne.point A.pair,
    g.val A.pair.v = x.val := by
  intro x
  have s : Singular O A.pair.v := ⟨A.pair.vv,A.pair.qv⟩
  have w : O.B A.pair.u A.pair.v ≠ 0 := by rw [A.pair.uv]; exact neg_ne_zero.mpr (eta_ne O)
  have h : O.B A.pair.u x.val = O.B A.pair.u A.pair.v := by
    rw [O.B.swap x.val A.pair.u,x.property.2,O.B.swap A.pair.v A.pair.u,A.pair.vu]
  obtain ⟨g,u,v,j⟩ := A.full.carry (Recognition.inside O) s x.property.1 w h
  exact ⟨⟨g,u,v⟩,j⟩

theorem root_order : Nat.card (RankOne.point A.pair) = Nat.card K * width O := by
  letI : FiniteDimensional K (Rest P) := Module.Finite.of_finite
  let f (g : RankOne.point P) : UnitVectors O A.pair.u :=
    ⟨g.val A.pair.v,(show Singular O A.pair.v from ⟨A.pair.vv,A.pair.qv⟩).image (Recognition.inside O g.property.1),
      by simpa only [g.property.2] using ((Recognition.inside O g.property.1).1 _ _).trans A.pair.vu⟩
  have i : Function.Injective f := fun _ _ h => A.unique (congrArg Subtype.val h)
  have s : Function.Surjective f := by
    intro x
    obtain ⟨g,t⟩ := A.regular x
    exact ⟨g,Subtype.ext t⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩),unit_count,
    Module.natCard_eq_pow_finrank (K := K) (V := Rest P),rest_rank,A.dim,
    show 3-2 = 1 from rfl,pow_one]

abbrev cone (O : Model K V) := {x : Shell O 0 // x ≠ (⟨0,rfl,rfl⟩ : Shell O 0)}

include A in
theorem singular_order :
    Nat.card (cone O) = (Nat.card K-1)*(Nat.card K * width O + 1) := by
  have k : 2 ≤ Nat.card K := Finite.one_lt_card
  rw [cone,Index.except_one,SmallDegree.singular_count P,
    FiveDegree.one_null _ A.rest,A.dim,show 3-2 = 1 from rfl,pow_one,mul_one,
    mul_add (Nat.card K-1),mul_one]
  omega

include A in
theorem order :
    Nat.card (Recognition.Derived O) =
      (Nat.card K-1)*(Nat.card K * width O + 1)*(Nat.card K * width O) := by
  letI := Implementer.finiteLinear K V
  have r (x : cone O) : ∃ g ∈ D, g A.pair.u = x.val.val := by
    apply A.acts
    · exact ⟨x.val.property.1.trans (O.B.zero_right _),x.val.property.2.trans (q_origin O)⟩
    exact fun h => x.property (Subtype.ext h)
  choose j k t using r
  let f (p : cone O × RankOne.point P) : D :=
    ⟨j p.1 * p.2.val,(Recognition.Derived O).mul_mem (k p.1) p.2.property.1⟩
  have i : Function.Injective f := by
    rintro ⟨x,g⟩ ⟨y,h⟩ b
    have m : j x * g.val = j y * h.val := congrArg Subtype.val b
    have l := congrArg (fun u : V ≃ₗ[K] V => u A.pair.u) m
    simp only [LinearEquiv.mul_apply,g.property.2,h.property.2,t] at l
    have a : x = y := Subtype.ext (Subtype.ext l)
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel m))
  have s : Function.Surjective f := by
    intro g
    have n := g.val.map_ne_zero_iff.mpr (pair_nz P).1
    have b := (singular_u P).image (Recognition.inside O g.property)
    let x : cone O := ⟨⟨g.val A.pair.u,b.1.trans (O.B.zero_right _).symm,
      b.2.trans (q_origin O).symm⟩,fun h => n (congrArg Subtype.val h)⟩
    exact ⟨(x,⟨(j x)⁻¹*g.val,(Recognition.Derived O).mul_mem ((Recognition.Derived O).inv_mem (k x)) g.property,
      (j x).symm_apply_eq.mpr (t x).symm⟩),Subtype.ext (mul_inv_cancel_left (j x) g.val)⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩),Nat.card_prod,A.root_order,A.singular_order]

end Frame
end QIso.Supplement.Unital
