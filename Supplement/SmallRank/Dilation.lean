import Supplement.LowPolar.Axis

/-!
# Scaling by any unit

On a hyperbolic pair the first multiplier is the field
conjugate of the inverse second multiplier. With a marking
the involution is trivial, so the two multiply to one.
Taking the commutator with a translation realizes every
residual parameter as soon as the field has a unit other than one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Polar Isometry PolarPair LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def stretch (O : Model K V) (a : Kˣ) : (K × K) ≃ₗ[K] (K × K) :=
  (LinearEquiv.smulOfUnit (Units.map O.s.σ.toMonoidHom a)).prodCongr
    (LinearEquiv.smulOfUnit a⁻¹)

theorem stretch_apply (a : Kˣ) (x : K × K) :
    stretch O a x = (O.s.σ (a : K)*x.1,((a : K)⁻¹)*x.2) := by
  rw [←Units.val_inv_eq_inv_val]
  rfl

theorem dilation (P : Pair O) (a : Kˣ) :
    ∃ g ∈ fullGroup O, g P.u = O.s.σ (a : K) • P.u ∧
      g P.v = (a : K)⁻¹ • P.v ∧
      ∀ w, O.B P.u w = 0 → O.B P.v w = 0 → g w = w := by
  refine ⟨extend P (stretch O a),?_,?_,?_,?_⟩
  · apply LowPolar.isometry
    · intro x y
      simp only [stretch_apply,Pair.plane,map_mul,O.s.invol,map_inv₀]
      have n := (map_ne_zero O.s.σ).mpr a.ne_zero
      field_simp
    intro h x
    rw [stretch_apply,(O.extra h).1.identity]
    field_simp
  · have h := evaluate P (stretch O a) (1,0) 0
    rw [stretch_apply,P.part.apply,P.part.apply] at h
    change extend _ _ ((1 : K) • P.u + (0 : K) • P.v + 0) =
      (O.s.σ (a : K) * 1) • P.u + ((a:K)⁻¹*0) • P.v + 0 at h
    simpa only [one_smul,zero_smul,add_zero,mul_zero,mul_one] using h
  · have h := evaluate P (stretch O a) (0,1) 0
    rw [stretch_apply,P.part.apply,P.part.apply] at h
    change extend _ _ ((0 : K) • P.u + (1 : K) • P.v + 0) =
      (O.s.σ (a : K) * 0) • P.u + ((a:K)⁻¹*1) • P.v + 0 at h
    simpa only [one_smul,zero_smul,add_zero,zero_add,mul_zero,mul_one] using h
  intro w p q
  have m : w ∈ P.part.rest := by
    apply (P.part.orth _).mpr
    intro y
    change O.B (y.1 • P.u + y.2 • P.v) w = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,p,q,mul_zero,mul_zero,zero_add]
  have h := evaluate P (stretch O a) 0 ⟨w,m⟩
  simp only [map_zero,Sesqui.Part.apply,zero_add] at h
  exact h

open Recognition
variable {x u w : V} {a b : K} {g h : V ≃ₗ[K] V}

theorem divide [Finite V] (s : Singular O x) (p : O.B x w = 0) (q : O.B x u = 0)
    (l : Slide O x (w+u) a g) (r : Slide O x u b h) :
    ∃ d, Slide O x w d (g*h⁻¹) := by
  obtain ⟨t,_,e,y⟩ := translation s p
  have m := l.difference (y.mul r s p q) s (by rw [O.B.add,p,q,zero_add])
  have k := m.slide.mul y s (O.B.zero_right _) p
  rw [zero_add,mul_inv_rev,←mul_assoc,inv_mul_cancel_right] at k
  exact ⟨_,k⟩

theorem slide_unit [Finite V] (P : Pair O) {a : Kˣ} (n : (a : K) ≠ 1)
    (p : O.B P.u w = 0) (q : O.B P.v w = 0) :
    HasSlide (Recognition.Derived O) O P.u w := by
  let c := ((a : K) - 1)⁻¹
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  have u : O.B P.u (c • w) = 0 := by rw [O.B.scale,p,mul_zero]
  have v : O.B P.v (c • w) = 0 := by rw [O.B.scale,q,mul_zero]
  obtain ⟨g,k,t,b⟩ := translation s u
  obtain ⟨j',j,h,_,r'⟩ := dilation P a
  have r := b.conj j
  rw [h,r' _ u v] at r
  have l := r.scale
  have z : (a : K) * c = 1+c := by
    have d := mul_inv_cancel₀ (sub_ne_zero.mpr n)
    rw [sub_mul,one_mul] at d
    exact sub_eq_iff_eq_add.mp d
  rw [O.s.invol,smul_smul,z,add_smul,one_smul] at l
  exact ⟨_,Subgroup.commutator_mem_commutator j k,divide s p u l b⟩

theorem over_two [Finite V] [Finite K] (P : Pair O) (large : 2 < Nat.card K)
    (p : O.B P.u w = 0) (q : O.B P.v w = 0) :
    HasSlide (Recognition.Derived O) O P.u w := by
  haveI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [Nat.card_units]; omega)
  obtain ⟨a,h⟩ := exists_ne (1 : Kˣ)
  exact slide_unit P (a := a) (fun e => h (Units.ext e)) p q

end QIso.Supplement.SmallRank
