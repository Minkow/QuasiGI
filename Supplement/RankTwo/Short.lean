import Supplement.RankTwo.Range
import Supplement.SmallRank.Dilation
import Supplement.PolarPair.Growth
import Supplement.Recognition.PerpSpan

/-!
# Short roots on two hyperbolic planes

For independent perpendicular singular vectors a scaling at the first
endpoint gives the root as a commutator. A third singular direction
reduces proportional parameters to the independent case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry
open Polar hiding step
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z : V} {W : Submodule K V}

open PolarPair FullDegree
variable [Finite K] [Finite V]

theorem short_independent (q : 2 < Nat.card K) (s : Singular O x) (t : Singular O y)
    (n : x ≠ 0) (out : y ∉ (K ∙ x : Submodule K V)) (p : O.B x y = 0) :
    HasShort (Derived O) O x y := by
  have b : x ∉ (K ∙ y : Submodule K V) := by
    intro h
    obtain ⟨a,l⟩ := Submodule.mem_span_singleton.mp h
    have k : a ≠ 0 := fun w => n (l.symm.trans (by rw [w,zero_smul]))
    exact out (Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [←l,inv_smul_smul₀ k]⟩)
  obtain ⟨f,e,h⟩ := LinearMap.exists_extend_of_notMem (0 : (K ∙ y : Submodule K V) →ₗ[K] K) b 1
  obtain ⟨v,rfl⟩ := represents O.B f
  have l : O.B v y = 0 := DFunLike.congr_fun e ⟨y,mem_span_singleton_self _⟩
  obtain ⟨d,r,g,u⟩ := O.adjust s.1 s.2 (show O.B v x = 1 from h)
  let P : Pair O := ⟨x,_,s.1,g,r,s.2,u⟩
  have m : O.B P.v y = 0 := by
    change O.B (v+d • x) y = 0
    rw [O.B.add_left,O.B.scale_left,l,p,mul_zero,zero_add]
  letI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨a,w⟩ := exists_ne (1 : Kˣ)
  let c := ((a : K)-1)⁻¹
  have k : (a : K)*c = 1+c := by
    have i := mul_inv_cancel₀ (sub_ne_zero.mpr (show (a:K) ≠ 1 from fun e => w (Units.ext e)))
    rw [sub_mul,one_mul] at i
    exact sub_eq_iff_eq_add.mp i
  have i : O.B x (c • y) = 0 := by rw [O.B.scale,p,mul_zero]
  obtain ⟨j,z⟩ := root s (t.scale c) i
  obtain ⟨f,r,l,_,w⟩ := SmallRank.dilation P a
  have v := (show Short O P.u (c • y) j.val from z).conj r
  rw [l,w _ i (by rw [O.B.scale,m,mul_zero])] at v
  have u := v.scale
  rw [O.s.invol,smul_smul,k,add_smul,one_smul] at u
  obtain ⟨b,d⟩ := root s t p
  have j' := (show Short O x y b.val from d).slide.mul
    (show Short O x (c • y) j.val from z).slide s p i
  rw [O.B.scale,t.1,mul_zero,mul_zero,zero_add,zero_add] at j'
  have e : f*j.val*f⁻¹ = b.val*j.val := LinearEquiv.ext fun y => (u y).trans (j'.short y).symm
  have a' := Subgroup.commutator_mem_commutator r j.property
  rw [commutatorElement_def,e,mul_inv_cancel_right] at a'
  exact ⟨_,a',d⟩

theorem PolarRange.short (r : PolarRange O) (s : Singular O x) (t : Singular O y)
    (p : O.B x y = 0) : HasShort (Derived O) O x y := by
  by_cases hi : 5 ≤ finrank K V
  · exact short_derived hi s t p
  have q := (r.resolve_left hi).2.2
  by_cases n : x = 0
  · subst x
    exact ⟨1,Subgroup.one_mem _,fun v => by simp [step,O.B.zero_left]⟩
  by_cases out : y ∈ (K ∙ x : Submodule K V)
  · obtain ⟨P,l,k⟩ := r.spare x
    have m := O.B.flip_zero (l _ (mem_span_singleton_self x))
    have b := O.B.flip_zero (l _ out)
    have u : y + P.u ∉ (K ∙ x : Submodule K V) := by
      intro h
      have a := k _ h
      rw [O.B.add,k _ out,P.vu,zero_add] at a
      exact one_ne_zero a
    have v : (-1 : K) • P.u ∉ (K ∙ x : Submodule K V) := by
      intro h
      have a := k _ h
      rw [O.B.scale,P.vu,mul_one] at a
      exact neg_ne_zero.mpr one_ne_zero a
    have c : O.B x (y + P.u) = 0 := by rw [O.B.add,p,m,zero_add]
    have d : O.B x ((-1 : K) • P.u) = 0 := by rw [O.B.scale,m,mul_zero]
    have f := short_independent q s (t.add (singular_u P) b) n u c
    have g := short_independent q s ((singular_u P).scale _) n v d
    have a := f.add g s c d (by rw [O.B.scale,O.B.add_left,b,P.uu,zero_add,mul_zero])
    rwa [neg_one_smul,add_neg_cancel_right] at a
  exact short_independent q s t n out p

end QIso.Supplement.Recognition
