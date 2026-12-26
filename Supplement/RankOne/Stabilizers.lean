import Supplement.SmallRank.Count
import Supplement.SmallRank.Difference
import Supplement.Recognition.Opposite

/-!
# Counting two endpoint images in the derived subgroup

A second endpoint has a prescribed pairing and must be singular.
Bound its choices by the actual admissible width. Keep the
intersection with the derived group for the final stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

variable (P : Pair O)

def point (P : Pair O) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | g ∈ Recognition.Derived O ∧ g P.u = P.u}
  one_mem' := ⟨(Recognition.Derived O).one_mem,rfl⟩
  mul_mem' {g h} r s := ⟨(Recognition.Derived O).mul_mem r.1 s.1,by
    rw [LinearEquiv.mul_apply,s.2,r.2]⟩
  inv_mem' {g} r := ⟨(Recognition.Derived O).inv_mem r.1,g.symm_apply_eq.mpr r.2.symm⟩

def both (P : Pair O) : Subgroup (V ≃ₗ[K] V) :=
  point P ⊓ point (reverse P)

variable [Finite V] [Finite K]

theorem counting (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card T ≤ Nat.card K ^ finrank K V *
      (Nat.card K ^ (finrank K V - 2) * width O * Nat.card (both P)) := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional K (Rest P) := Module.Finite.of_finite
  have a : Nat.card T ≤ Nat.card (Recognition.Derived O) := by
    rw [Nat.card_congr e.toEquiv]
    exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center (Recognition.Derived O)))
  have p : Nat.card (Recognition.Derived O) ≤ Nat.card V * Nat.card (point P) := by
    apply Index.label_count _ Subtype.val Subtype.val_injective (fun g : Recognition.Derived O => g.val P.u)
    intro x y h
    exact ⟨(Recognition.Derived O).mul_mem ((Recognition.Derived O).inv_mem y.property)
      x.property,y.val.symm_apply_eq.mpr h⟩
  let f (g : point P) : UnitVectors O P.u :=
    ⟨g.val P.v,(show Singular O P.v from ⟨P.vv,P.qv⟩).image (inside O g.property.1),
      by simpa only [g.property.2] using ((inside O g.property.1).1 P.v P.u).trans P.vu⟩
  have b : Nat.card (point P) ≤ Nat.card (UnitVectors O P.u) * Nat.card (both P) := by
    apply Index.label_count _ Subtype.val Subtype.val_injective f
    intro x y h
    have k := (point P).mul_mem ((point P).inv_mem y.property) x.property
    exact ⟨k,k.1,y.val.symm_apply_eq.mpr (congrArg Subtype.val h)⟩
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V)] at p
  rw [unit_count,Module.natCard_eq_pow_finrank (K := K) (V := Rest P),rest_rank] at b
  exact a.trans (p.trans (Nat.mul_le_mul_left _ b))

theorem big_plane (h : finrank K V = 4) : Nat.card (both P) ≤ Nat.card K ^ 3 := by
  letI := Implementer.finiteLinear K V
  have i : both P ≤ Index.fixes O.B (Isometry.plane K P.u P.v) := by
    intro g m
    refine ⟨(inside O m.1.1).1,?_⟩
    intro v l
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp l
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
    rw [map_add,map_smul,map_smul,m.1.2,show g P.v = P.v from m.2.2]
  have t := (Nat.pow_le_pow_left (Subgroup.card_le_of_le i) 2).trans (Index.triangular O.B _)
  have z : finrank K (Rest P) = 2 := by rw [rest_rank,h]
  change Nat.card (both P)^2 ≤ Nat.card K ^ (finrank K (Rest P) * (finrank K (Rest P)+1)) at t
  rw [z] at t
  exact le_of_not_gt fun l => (Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)).not_ge
    (by rw [←pow_mul]; exact t)

end QIso.Supplement.RankOne
