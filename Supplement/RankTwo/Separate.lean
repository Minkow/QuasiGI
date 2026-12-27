import Supplement.SmallDegree.Conjugate
import Supplement.RankTwo.Fourth

/-!
# Disjoint families over distinct scalar characters

All companions of a character agree with it on long roots.
A single detected long root distinguishes two different dilations
after division of its parameter by the difference of fourth powers.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic Index
variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V]
variable {X : Type w} [MulAction (Recognition.Derived O) X] {Z : Type u} [CommGroup Z]
open SmallDegree

omit [Finite K] in
theorem same {χ : Support (group P) X Z} (ψ : SmallDegree.Family P χ) {g : group P} {t : K}
    (l : Long O P.u t g.val.val) : ψ.val.val g = χ.val g := by
  obtain ⟨u,_,e⟩ := ψ.property.2
  have s : param P g = 0 := unique P (spec P g) (show Param P g.val 0 from ⟨t,l.slide⟩)
  exact e _ (by rw [s,Submodule.coe_zero,O.B.zero_right])

theorem apart (hi : PolarRange O) (h : Flat O) (q : 2 < Nat.card K)
    (c : (2 : K) = 0) {χ : Support (group P) X Z} (n : ¬ Constant P χ.val)
    {a b : Kˣ} (ψ φ : SmallDegree.Family P χ)
    (m : ∀ g, ψ.val.val (act P h a g) = φ.val.val (act P h b g)) : a = b := by
  by_contra k
  have u : (a : K)^4 - (b : K)^4 ≠ 0 := sub_ne_zero.mpr (fun e => k (fourth c e))
  obtain ⟨x,t,_,s,d⟩ := detected P hi h q χ.val n 0
  let w := t / ((a : K)^4 - (b : K)^4)
  obtain ⟨g,j⟩ := slides P hi h 0 w
  have r := scale P h a (g := g) (t := w) (Slide.long j)
  have l := scale P h b (g := g) (t := w) (Slide.long j)
  have e := (same P ψ r).symm.trans ((m g).trans (same P φ l))
  have p := r.slide.difference l.slide (h P.u) (O.B.zero_right _)
  rw [←mul_sub,show w * ((a : K)^4 - (b : K)^4) = t from div_mul_cancel₀ _ u] at p
  have v : act P h a g * (act P h b g)⁻¹ = x :=
    Subtype.ext (Subtype.ext (LinearEquiv.ext fun y => (p y).trans ((Slide.long s) y).symm))
  apply d
  rw [←v,map_mul,map_inv,mul_inv_eq_one]
  exact e

end QIso.Supplement.RankTwo
