import Supplement.NormCircle.Product
import Supplement.RankOne.Line

/-!
# The perpendicular summand in chart coordinates

A point of the last summand has no component along the
reserved pair. The noncentral rotation found in the norm
coordinates therefore provides two independent tail vectors.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

open Polar Isometry
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {X : Type v} [AddCommGroup X] [Module K X]
  {P : Pair O} {g : V ≃ₗ[K] V}
open PolarPair SmallRank Trim Recognition
variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0
variable [Finite V] [Finite K]

omit [Finite V] [Finite K] in
theorem ortho (z : C.W) : tail C z ∈ (P₀).part.rest := by
  apply ((P₀).part.orth _).mpr
  intro y
  change O.B (y.1 • L + y.2 • R) _ = 0
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,E_tail,F_tail,mul_zero,mul_zero,zero_add]

omit [Finite K] in
theorem identify : ∃ i : C.W ≃ₗ[K] (P₀).part.rest,
    ∀ z, (i z).val = tail C z := by
  let f := (tail C).codRestrict (P₀).part.rest (ortho C)
  have k : Function.Injective f := by
    intro x y h
    have j : tail C x = tail C y := congrArg Subtype.val h
    have p := congrArg (coord C) j
    rw [tail_entry,tail_entry] at p
    exact congrArg Prod.snd p
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  letI : FiniteDimensional K (P₀).part.rest := Module.Finite.of_finite
  have d : finrank K C.W = finrank K (P₀).part.rest := by
    have h := C.rank
    have b := (P₀).rank
    omega
  exact ⟨LinearEquiv.ofBijective f ⟨k,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp k⟩,fun _ => rfl⟩

theorem two_vectors (d : finrank K V = 4) (b : PolarPair.Anisotropic C)
    (h : ∀ x, O.s.σ x = x) (q : 3 < Nat.card K) :
    ∃ g x y, Rotor P₀ g ∧ g (tail C x) = tail C y ∧
      y ∉ (K ∙ x : Submodule K C.W) ∧ x ≠ 0 := by
  obtain ⟨i,k⟩ := identify C
  have v : ∀ z, (P₀).residual.N z = 0 → z = 0 := by
    intro z
    obtain ⟨a,rfl⟩ := i.surjective z
    intro t
    change O.N (i a).val = 0 at t
    rw [k] at t
    exact i.map_eq_zero_iff.mpr (b.off_tail _ (O.vanishes t))
  obtain ⟨g,s⟩ := rotate P₀ d h q v
  obtain ⟨x,y,m,a⟩ := s.off
  obtain ⟨u,rfl⟩ := i.surjective x
  obtain ⟨w,rfl⟩ := i.surjective y
  have p : w ∉ (K ∙ u : Submodule K C.W) := by
    intro f
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp f
    exact a (Submodule.mem_span_singleton.mpr ⟨c,(map_smul _ _ _).symm⟩)
  refine ⟨g,u,w,s,by rwa [←k,←k],p,?_⟩
  intro l
  rw [l,map_zero,Submodule.coe_zero,map_zero] at m
  have eq : i w = 0 := Subtype.ext m.symm
  exact a (eq.symm ▸ Submodule.zero_mem _)

end QIso.Supplement.NormCircle
