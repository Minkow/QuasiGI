import Supplement.FixedPair.Field

/-!
# Choosing an upper triangular word

Write A = 1 + z and B = 1 + u A, where u is a nonzero fixed
scalar. At most one choice makes B squared fixed, and at most
one makes z B / A fixed. The second exclusion keeps the lower
diagonal entry of the word nonzero.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

variable (m : s.σ z ≠ z)
include m

theorem one_plus : 1+z ≠ 0 := by
  intro h
  have t := congrArg s.σ h
  rw [map_add,map_one,map_zero] at t
  exact m (add_left_cancel (t.trans h.symm))

def B (z : K) (u : fixedUnits s) := 1 + (u.val : K) * (1+z)

theorem first {u v : fixedUnits s} (x : s.σ (B z u ^ 2) = B z u ^ 2)
    (y : s.σ (B z v ^ 2) = B z v ^ 2) : u = v := by
  have k (a : fixedUnits s) (e : s.σ (B z a ^ 2) = B z a ^ 2) :
      (a.val : K) * ((1+s.σ z) + (1+z)) = -2 := by
    rw [map_pow] at e
    unfold B at e
    rw [map_add,map_one,map_mul,unit_fixed,map_add,map_one] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with q|q
    · exact (m (add_left_cancel (mul_left_cancel₀ a.val.ne_zero (add_left_cancel q)))).elim
    linear_combination q
  have h : (1+s.σ z) + (1+z) ≠ 0 := by
    intro e
    have p := k u x
    rw [e,mul_zero] at p
    apply m
    linear_combination e - (1+z) * p
  exact Subtype.ext (Units.ext (mul_right_cancel₀ h ((k u x).trans (k v y).symm)))

theorem second {u v : fixedUnits s} (x : s.σ (z*B z u/(1+z)) = z*B z u/(1+z))
    (y : s.σ (z*B z v/(1+z)) = z*B z v/(1+z)) : u = v := by
  have q (a : fixedUnits s) : z*B z a/(1+z) = z/(1+z) + z*(a.val : K) := by
    unfold B
    have := one_plus m
    field_simp
  rw [q,map_add,map_mul,unit_fixed] at x y
  apply Subtype.ext
  apply Units.ext
  apply mul_left_cancel₀ (sub_ne_zero.mpr m)
  linear_combination x - y

theorem choose [Finite K] (r : Enough s) :
    ∃ u : fixedUnits s, s.σ (B z u ^ 2) ≠ B z u ^ 2 ∧
      s.σ (z*B z u/(1+z)) ≠ z*B z u/(1+z) := by
  by_contra! h
  let bad (u : fixedUnits s) := s.σ (B z u ^ 2) = B z u ^ 2
  let f (u) := decide (bad u)
  have inj : Function.Injective f := by
    intro u v e
    have t : bad u ↔ bad v := by simp only [f,decide_eq_decide] at e; exact e
    by_cases b : bad u
    · exact first m b (t.mp b)
    exact second m (h u b) (h v (mt t.mpr b))
  exact r.not_ge ((Nat.card_le_card_of_injective f inj).trans (by simp))

theorem parameters [Finite K] (r : Enough s) :
    ∃ u v w D : K, s.σ u = u ∧ s.σ v = v ∧ s.σ w = w ∧
      D = (1 + z) + z * v * (1 + u * (1+z)) ∧
      1 + u * (1+z) + w * D = 0 ∧ s.σ (D^2) ≠ D^2 := by
  obtain ⟨u,k,t⟩ := choose m r
  obtain ⟨x,y,h,i,e⟩ := RankOne.decompose s.invol m ((1+z)/B z u)
  have nz : B z u ≠ 0 := shifted m u
  have q := (eq_div_iff nz).mp e
  have n : x ≠ 0 := by
    intro p
    rw [p,zero_add] at e
    have b : z * B z u / (1+z) = y⁻¹ := by
      rw [←inv_div,inv_inj]
      have l := nonzero m
      rw [←mul_div_cancel_right₀ y l,e]
      field_simp
    exact t (by rw [b,map_inv₀,i])
  refine ⟨u.val,-y,-x⁻¹,x * B z u,unit_fixed u,by rw [map_neg,i],
    by rw [map_neg,map_inv₀,h],?_,?_,?_⟩
  · change x * B z u = 1+z + z * -y * B z u
    linear_combination q
  · change B z u + -x⁻¹ * (x * B z u) = 0
    rw [neg_mul,inv_mul_cancel_left₀ n,add_neg_cancel]
  rw [mul_pow,map_mul,map_pow,h]
  exact fun p => k (mul_left_cancel₀ (pow_ne_zero _ n) p)

end QIso.Supplement.FixedPair
