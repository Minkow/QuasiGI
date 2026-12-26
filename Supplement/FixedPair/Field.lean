import Supplement.RankOne.Squares
import Supplement.SmallRank.Ready
import Supplement.PolarPair.Nonzero

/-!
# Two generators on a quadratic field extension

For an involutory automorphism, every nonfixed element and one
span the field over the fixed field. A square can be chosen
nonfixed, and so can a cube provided there is a second nonzero
fixed scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

def Enough (s : Shape K) := 2 < Nat.card (fixedUnits s)

theorem unit_fixed (x : fixedUnits s) : s.σ x.val = (x.val : K) :=
  (divU_iff _ _).mp x.property

theorem square_unit [Finite K] (r : Enough s) :
    ∃ x : fixedUnits s, (x.val : K)^2 ≠ 1 := by
  obtain ⟨x,p⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := fixedUnits s)
  have n : (x.val : K)^2 ≠ 1 := by
    intro z
    have u : x^2 = 1 := Subtype.ext (Units.ext (by
      rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val,z]; rfl))
    exact r.not_ge (p.ge.trans (orderOf_le_of_pow_eq_one (by decide) u))
  exact ⟨x,n⟩

theorem square [Finite K] (h : Twisted s) : ∃ a : K, s.σ (a^2) ≠ a^2 := by
  by_contra! f
  obtain ⟨x,m⟩ := h
  obtain ⟨u,v,rfl⟩ := SL.difference x
  exact m (by rw [map_sub,f,f])

theorem cube [Finite K] (h : Twisted s) (r : Enough s) : ∃ a : K, s.σ (a^3) ≠ a^3 := by
  by_contra! f
  obtain ⟨x,m⟩ := h
  have d := sub_ne_zero.mpr m
  have b : s.σ x ^ 3 = x ^ 3 := (map_pow _ _ _).symm.trans (f x)
  have c : (3 : K) ≠ 0 := by
    intro e
    apply pow_ne_zero 3 d
    linear_combination b + (s.σ x * x * (x - s.σ x)) * e
  have k (u : K) (p : s.σ u = u) (n : u ≠ 0) : s.σ x + x + u = 0 := by
    have l := f (x+u)
    rw [map_pow,map_add,p] at l
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero c d) n)
    rw [mul_zero]
    linear_combination l - b
  haveI := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < Nat.card (fixedUnits s) from lt_trans (by decide) r)
  obtain ⟨a,h⟩ := exists_ne (1 : fixedUnits s)
  exact h (Subtype.ext (Units.ext (add_left_cancel
    ((k _ (unit_fixed a) a.val.ne_zero).trans (k 1 (map_one _) one_ne_zero).symm))))

theorem nonzero (m : s.σ z ≠ z) : z ≠ 0 := fun e => m (by rw [e,map_zero])

theorem shifted (m : s.σ z ≠ z) (u : fixedUnits s) :
    1 + (u.val : K) * (1 + z) ≠ 0 := by
  intro h
  have e := congrArg s.σ h
  rw [map_add,map_one,map_mul,unit_fixed,map_add,map_one,map_zero] at e
  exact m (add_left_cancel (mul_left_cancel₀ u.val.ne_zero (add_left_cancel (e.trans h.symm))))

end QIso.Supplement.FixedPair
