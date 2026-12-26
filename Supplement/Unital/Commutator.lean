import Supplement.Unital.Fibre

/-!
# Commuting with one nonscalar translation

Commutators with any one translation of nonzero vector parameter
fill the scalar kernel. This works in even characteristic as well,
since the field involution is nontrivial.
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
local notation "Z₀" => MonoidHom.ker (projection A.pair)

include A in
omit [Finite K] in
theorem not_flat : ¬ FullDegree.Flat O := by
  intro f
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp (by rw [A.rest]; exact Nat.zero_lt_one)
  obtain ⟨u,n⟩ := exists_ne (0 : R)
  exact PolarIndex.regular A.pair.residual A.rest n (f u.val).1

omit [Finite K] in
theorem zero_iff (g : U) : g ∈ Z₀ ↔ param P₀ g = 0 :=
  ⟨fun h => Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp h),
   fun h => MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd h)⟩

omit [Finite K] in
theorem scalar_central : Z₀ ≤ center U := by
  intro g m
  obtain ⟨t,h⟩ := (A.long_iff g).mp m
  apply Subgroup.mem_center_iff.mpr
  intro k
  have c := h.slide.commutes (Recognition.inside O k.val.property)
    (A.fixes k.property) (map_zero _)
  exact Subtype.ext (Subtype.ext c.eq)

omit [Finite K] in
theorem comm_mem (g h : U) : ⁅g,h⁆ ∈ Z₀ := by
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem comm_onto {g : U} (n : g ∉ Z₀) (z : U) (m : z ∈ Z₀) :
    ∃ h : U, ⁅h,g⁆ = z := by
  obtain ⟨t,l⟩ := (A.long_iff z).mp m
  have v := l.admits (singular_u P₀) (nz_u P₀) (Recognition.inside O z.val.property)
  obtain ⟨a,r⟩ := coefficient v (Or.inl A.not_flat)
  obtain ⟨y,k⟩ := A.pair.residual.unit (mt (A.zero_iff g).mpr n)
  obtain ⟨h,b⟩ := A.onto (A.pair.residual.B.σ.symm a • y)
  have p := spec P₀ h
  rw [b] at p
  obtain ⟨c,f⟩ := p
  obtain ⟨d,w⟩ := spec P₀ g
  have u : O.B (A.pair.residual.B.σ.symm a • y).val (param P₀ g).val = a := by
    change A.pair.residual.B (A.pair.residual.B.σ.symm a • y) (param P₀ g) = a
    rw [A.pair.residual.B.scale_left,k,mul_one]
    exact A.pair.residual.B.σ.apply_symm_apply a
  have s := scalar_formula (singular_u P₀) (left P₀ (A.pair.residual.B.σ.symm a • y))
    (left P₀ (param P₀ g)) f w u r
  exact ⟨h,Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => (s x).trans (l x).symm))⟩

theorem commutators (z : U) (m : z ∈ Z₀) :
    ∃ g h : U, ⁅g,h⁆ = z := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp (by rw [A.rest]; exact Nat.zero_lt_one)
  obtain ⟨u,n⟩ := exists_ne (0 : R)
  obtain ⟨h,k⟩ := A.onto u
  obtain ⟨g,b⟩ := A.comm_onto (g := h) (fun v => n (k.symm.trans ((A.zero_iff _).mp v))) z m
  exact ⟨g,h,b⟩

end Frame
end QIso.Supplement.Unital
