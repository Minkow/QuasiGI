import Supplement.Mirror.Weights

/-!
# Using the two long-root groups to return to the original pivot

Conjugating the first root group across the plane incurs a norm
factor. Dividing it out on the parameter works in every characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

theorem other (s : Pivot.Centered H O P.u) (p : Across P j) (m : j ∈ H) :
    Pivot.Centered H O P.v := by
  obtain ⟨i,a,b,n,_,u,_⟩ := p
  intro t k
  have z : a * O.s.σ a ≠ 0 := mul_ne_zero n ((map_ne_zero _).mpr n)
  have r : PolarPair.Admits O (t / (a * O.s.σ a)) := by
    refine ⟨?_,fun h => by rw [k.marked h,zero_div]⟩
    rw [map_div₀,map_mul,O.s.invol,k.equation,mul_comm (O.s.σ a),div_mul_eq_mul_div]
  obtain ⟨g,f,h⟩ := s _ r
  have y := h.conj (inside O i)
  rw [u] at y
  have l := y.scale
  rw [mul_assoc,div_mul_cancel₀ _ z] at l
  exact ⟨_,H.mul_mem (H.mul_mem m f) (H.inv_mem m),l⟩

theorem return_line (s : Pivot.Centered H O P.u) (t : Pivot.Centered H O P.v)
    (u : Hyperbolic.Twisted O.s) :
    ∃ g ∈ H, (∃ a : K, a ≠ 0 ∧ g P.v = a • P.u) ∧
      ∀ z : P.part.rest, g z.val = z.val := by
  obtain ⟨a,n,e⟩ := RankOne.partner_parameter P (Or.inl u)
  have k := RankOne.to_long e
  have l : PolarPair.Admits O a⁻¹ := by
    refine ⟨?_,fun h => (n (e.2 h)).elim⟩
    have d := k.equation
    rw [O.s.invol] at d
    rw [map_inv₀]
    apply mul_left_cancel₀ ((map_ne_zero O.s.σ).mpr n)
    rw [mul_inv_cancel₀ ((map_ne_zero _).mpr n),mul_left_comm,←d,inv_mul_cancel₀ n]
  obtain ⟨f,i,r⟩ := s _ k
  obtain ⟨g,m,q⟩ := t _ l
  refine ⟨g*f,H.mul_mem m i,⟨-a,neg_ne_zero.mpr n,?_⟩,?_⟩
  · have d := k.equation
    rw [O.s.invol] at d
    rw [LinearEquiv.mul_apply,r,P.uv,mul_neg,←d,q,O.B.add,O.B.scale,P.vv,P.vu,mul_one,
      zero_add,mul_neg,inv_mul_cancel₀ n,neg_smul (1 : K),one_smul]
    abel
  intro z
  rw [LinearEquiv.mul_apply,r,left,mul_zero,zero_smul,add_zero,q,right,mul_zero,zero_smul,
    add_zero]

theorem across_move (sub : H ≤ fullGroup O) (p : Across P j) (m : j ∈ H)
    (s : Pivot.Centered H O P.u) (u : Hyperbolic.Twisted O.s) {z y : P.part.rest}
    (l : z.val ∈ growth H (singular_u P)) (v : j z.val = y.val) :
    y.val ∈ growth H (singular_u P) := by
  obtain ⟨g,i,⟨b,n,r⟩,q⟩ := return_line s (other s p m) u
  obtain ⟨_,a,_,k,_,w,_⟩ := p
  have e : (g*j) P.u = (a*b) • P.u := by
    rw [LinearEquiv.mul_apply,w,map_smul,r,smul_smul]
  have f := H.mul_mem i m
  have h := SmallRank.move_line l f (sub f) e (mul_ne_zero k n)
  rwa [LinearEquiv.mul_apply,v,q] at h

end QIso.Supplement.Mirror
