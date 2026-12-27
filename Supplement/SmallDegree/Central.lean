import Supplement.FullDegree.Conclusion
import Supplement.RankOne.Long
import Supplement.Simplicity.Translations

/-!
# Detecting a slide on a prescribed residual direction

In a totally alternating space every scalar is admissible. Over
a field with more than two elements any difference is a difference
of two nonzero scalars. A character nontrivial on the scalar kernel
therefore sees a slide with nonzero scalar on each direction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable (P : Pair O)
local notation "R" => P.part.rest

include P in
theorem all_admit (h : Flat O) (t : K) : PolarPair.Admits O t := by
  have r : Admissible O (O.s.σ t) :=
    (admissible_iff (h P.u) (h P.v) P.vu _).mp (h _)
  have e := RankOne.to_long r
  rwa [O.s.invol] at e

variable [Finite K] [Finite V]

theorem slides (hi : 5 ≤ finrank K V) (h : Flat O) (u : R) (t : K) :
    ∃ g : group P, Slide O P.u u.val t g.val.val := by
  obtain ⟨g,a,b⟩ := short_derived hi (h P.u) (h u.val) (left P u)
  obtain ⟨k,m,l⟩ := Simplicity.long (.inl hi) (h P.u) (all_admit P h t)
  have e := b.slide.mul l.slide (h P.u) (left P u) (O.B.zero_right _)
  rw [O.B.zero_right,mul_zero,add_zero,zero_add,add_zero] at e
  exact ⟨⟨⟨g*k,Subgroup.mul_mem _ a m⟩,u,t,e⟩,e⟩

omit [Finite V] in
theorem difference_nonzero (q : 2 < Nat.card K) (t : K) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a-b = t := by
  haveI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  by_cases n : t = 0
  · exact ⟨1,1,one_ne_zero,one_ne_zero,(sub_self _).trans n.symm⟩
  obtain ⟨a,e⟩ := exists_ne (Units.mk0 t n)
  have m : a.val ≠ t := fun k => e (Units.ext k)
  exact ⟨a.val,a.val-t,a.ne_zero,sub_ne_zero.mpr m,sub_sub_cancel _ _⟩

theorem detected (hi : 5 ≤ finrank K V) (h : Flat O) (q : 2 < Nat.card K)
    {Z : Type u} [CommGroup Z] (χ : group P →* Z) (b : ¬ Constant P χ) (u : R) :
    ∃ g : group P, ∃ t : K, t ≠ 0 ∧ Slide O P.u u.val t g.val.val ∧ χ g ≠ 1 := by
  unfold Constant at b
  push_neg at b
  obtain ⟨x,y,z,⟨c,s⟩,⟨d,k⟩,n⟩ := b
  obtain ⟨a,b,i,j,t⟩ := difference_nonzero q (c-d)
  obtain ⟨g,r⟩ := slides P hi h u a
  obtain ⟨f,l⟩ := slides P hi h u b
  by_cases e : χ g = 1
  · refine ⟨f,b,j,l,fun m => n ?_⟩
    have u := r.difference l (h P.u) (left P u)
    rw [t] at u
    have v := s.difference k (h P.u) (left P z)
    have w : x*y⁻¹ = g*f⁻¹ :=
      Subtype.ext (Subtype.ext (LinearEquiv.ext fun y => (v y).trans (u y).symm))
    rw [←mul_inv_eq_one,←map_inv,←map_mul,w,map_mul,map_inv,e,m,inv_one,mul_one]
  exact ⟨g,a,i,r,e⟩

end QIso.Supplement.SmallDegree
