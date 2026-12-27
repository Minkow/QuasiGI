import Supplement.Ree.Traces

/-!
# Anisotropy from the twisted coordinates

At norm zero the product of v and its mate vanishes. The equation
for the twist of v then forces v itself to vanish. The remaining
coordinates follow by the same argument, with no division or
normalization of a nonzero coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

theorem aux_identity (p : Triple K) :
    u S p * aux S p = (norm S p - p.1 * v S p) * delta S p -
      p.2.2 * (mate S p - v S p) := by
  unfold aux norm mate
  ring

variable {S} {p : Triple K}

theorem vanishing_v (h : norm S p = 0) : v S p = 0 := by
  have e := twist_norm S p
  rw [h,map_zero,zero_mul,add_zero] at e
  rcases mul_eq_zero.mp e.symm with d|d
  · exact d
  apply S.σ.injective
  rw [twist_v,h,d,mul_zero,mul_zero,sub_zero,map_zero]

theorem vanishing_u (h : norm S p = 0) : u S p = 0 := by
  have e := vanishing_v h
  have b := twist_v S p
  rw [e,h,map_zero,mul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at b
  rcases mul_eq_zero.mp b with d|d
  · exact d
  have r := aux_identity S p
  simp only [d,e,h,mul_zero,sub_zero,zero_mul] at r
  rcases mul_eq_zero.mp r with k|k
  · exact k
  apply S.σ.injective
  rw [twist_u,e,k,mul_zero,mul_zero,zero_add,map_zero]

theorem vanishing_b (h : norm S p = 0) (c : p.2.2 = 0) : p.2.1 = 0 := by
  have a := twist_u S p
  rw [vanishing_u h,vanishing_v h,map_zero,mul_zero,zero_add,aux,c,mul_zero,sub_zero,
    ←mul_assoc] at a
  rcases mul_eq_zero.mp a.symm with b|b
  · exact mul_self_eq_zero.mp b
  apply S.σ.injective
  rw [twist_b,vanishing_u h,tail,c,b,mul_zero,sub_zero,mul_zero,zero_add,map_zero]

@[simp] theorem norm_eq_zero (S : Twist K) {p : Triple K} : norm S p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,norm_zero]⟩
  have t := vanishing_u h
  have c : p.2.2 = 0 := by
    have s := vanishing_v h
    simp only [norm,t,s,mul_zero,zero_add] at h
    exact sq_eq_zero_iff.mp h
  have b := vanishing_b h c
  have a : p.1 = 0 := by simpa [u,b,c] using t
  exact Prod.ext a (Prod.ext b c)

end QIso.Supplement.Ree
