import Supplement.Chamber.Orientation
import Mathlib.Tactic.FieldSimp

/-!
# Semilinearity on one root group

An additive permutation normalizing the multiplicative scalings
is semilinear. Dividing by the image of one produces a field
automorphism over the prime field. No restriction on the
characteristic is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

namespace Axis
variable (R : Axis K G)

structure Weight (T : Subgroup G) : Prop where
  all : ∀ a : Kˣ, ∃ t ∈ T, ∀ x, MulAut.conj t (R.X x) = R.X (a*x)
  only : ∀ t ∈ T, ∃ a : Kˣ, ∀ x, MulAut.conj t (R.X x) = R.X (a*x)

theorem coordinates {f : MulAut G} (m : f • R.pos = R.pos) :
    ∃ g : K → K, Function.Injective g ∧ (∀ x, f (R.X x) = R.X (g x)) ∧
      ∀ x y, g (x+y) = g x + g y := by
  have h (x : K) : ∃ y, R.X y = f (R.X x) := by
    have v := (aut_mem (a := f)).mpr (R.X_mem x)
    rw [m] at v
    exact v
  choose g e using h
  refine ⟨g,fun x y d => R.inj (f.injective (by rw [←e,←e,d])),fun x => (e x).symm,?_⟩
  intro x y
  apply R.inj
  rw [e,R.plus,R.plus,map_mul,e,e]

theorem scale_law {T : Subgroup G} (w : R.Weight T) {f : MulAut G} (h : f • T = T)
    {g : K → K} (e : ∀ x, f (R.X x) = R.X (g x)) (a : Kˣ) :
    ∃ b : Kˣ, ∀ x, g (a*x) = b*g x := by
  obtain ⟨t,k,r⟩ := w.all a
  have j := (aut_mem (a := f)).mpr k
  rw [h] at j
  obtain ⟨b,s⟩ := w.only _ j
  refine ⟨b,fun x => R.inj ?_⟩
  rw [←e,←r,←s,←e,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

theorem field_label [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f : MulAut G} {g : K → K} (i : Function.Injective g)
    (e : ∀ x, f (R.X x) = R.X (g x)) (r : ∀ x y, g (x+y) = g x + g y)
    (l : ∀ x y, g (x*y) * g 1 = g x * g y) :
    ∃ a : Kˣ, ∃ σ : K ≃ₐ[ZMod p] K, ∀ x, f (R.X x) = R.X (a*σ x) := by
  have z : g 0 = 0 := R.inj (by rw [←e,R.zero,map_one])
  have n : g 1 ≠ 0 := fun k => one_ne_zero (i (k.trans z.symm))
  let s (x : K) := g x / g 1
  have j : Function.Injective s := fun x y h => i ((div_left_inj' n).mp h)
  have t (x y : K) : s (x*y) = s x * s y := by
    unfold s
    field_simp
    exact l x y
  let u : K ≃+* K :=
    { Equiv.ofBijective s ⟨j,Finite.surjective_of_injective j⟩ with
      map_mul' := t
      map_add' := fun x y => by
        change s _ = s _ + s _
        unfold s
        rw [r,add_div] }
  let σ : K ≃ₐ[ZMod p] K :=
    { u with
      commutes' := by
        intro a
        change u (algebraMap (ZMod p) K a) = _
        rw [←ZMod.natCast_zmod_val a,map_natCast,map_natCast] }
  refine ⟨Units.mk0 (g 1) n,σ,fun x => ?_⟩
  change _ = R.X (g 1 * (g x / g 1))
  rw [mul_div_cancel₀ _ n,e]

theorem semilinear [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {T : Subgroup G} (w : R.Weight T) {f : MulAut G} (h : f • T = T)
    (m : f • R.pos = R.pos) :
    ∃ a : Kˣ, ∃ σ : K ≃ₐ[ZMod p] K, ∀ x, f (R.X x) = R.X (a*σ x) := by
  obtain ⟨g,i,e,r⟩ := R.coordinates m
  apply R.field_label p i e r
  intro x y
  by_cases d : x = 0
  · have z : g 0 = 0 := R.inj (by rw [←e,R.zero,map_one])
    simp [d,z]
  obtain ⟨b,k⟩ := R.scale_law w h e (Units.mk0 x d)
  simp only [Units.val_mk0] at k
  have a := k 1
  rw [mul_one] at a
  rw [k,a]
  ring

end Axis

end QIso.Supplement.Hexagon
