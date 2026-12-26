import Supplement.RankOne.Long
import Supplement.SmallRank.Ready
import Supplement.PolarPair.Span

/-!
# Recovering all central parameters in a plane

A square diagonal multiplies a long-root coefficient by a fourth
power. Use two initial coefficients for the even and odd powers
of a generator of the fixed multiplicative group, then take
differences of squares.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

variable {x : Kˣ}

theorem even_odd (b : O.s.σ x = (x : K)) (u : axis P (x^2) ∈ H)
    (p : HasLong H O P.u d) (q : HasLong H O P.u (d*(x : K)^2)) (n : ℕ) :
    HasLong H O P.u (d*((x : K)^n)^2) := by
  match n with
  | 0 => rw [pow_zero,one_pow,mul_one]; exact p
  | 1 => rw [pow_one]; exact q
  | n+2 =>
    have f : O.s.σ ((x^2 : Kˣ) : K) = ((x^2 : Kˣ) : K) := by
      rw [Units.val_pow_eq_pow_val,map_pow,b]
    have v := (even_odd b u p q n).conj u (preserve P _ f)
    rw [LowPolar.first] at v
    obtain ⟨g,m,s⟩ := v
    have l := s.scale
    rw [f,Units.val_pow_eq_pow_val,mul_assoc,←sq,
      show d*((x:K)^n)^2*((x:K)^2)^2 = d*((x:K)^(n+2))^2 by rw [pow_add,mul_pow,mul_assoc]] at l
    exact ⟨_,m,l⟩

theorem all_long [Finite K] {x : fixedUnits O.s}
    (gen : ∀ y : fixedUnits O.s, y ∈ Submonoid.powers x)
    (n : d ≠ 0) (m : PolarPair.Admits O d)
    (u : axis P (x.val^2) ∈ H) (p : HasLong H O P.u d)
    (q : HasLong H O P.u (d*(x.val : K)^2)) :
    ∀ t, PolarPair.Admits O t → HasLong H O P.u t := by
  have roots (c : K) (f : O.s.σ c = c) : HasLong H O P.u (d*c^2) := by
    by_cases z : c = 0
    · rw [z,sq,zero_mul,mul_zero]
      exact ⟨_,H.one_mem,zero_long _ _⟩
    let y : fixedUnits O.s := ⟨Units.mk0 c z,(divU_iff _ _).mpr f⟩
    obtain ⟨k,e⟩ := (Submonoid.mem_powers_iff _ _).mp (gen y)
    have h : (x.val : K)^k = c := by rw [←Units.val_pow_eq_pow_val,←Subgroup.coe_pow,e]; rfl
    rw [←h]
    exact even_odd ((divU_iff _ _).mp x.property) u p q k
  intro t b
  obtain ⟨a,c,r,s,h⟩ := squares O.s.σ _ (ratio m b)
  have v := (roots a r).sub (roots c s) ⟨P.uu,P.qu⟩
  rwa [←mul_sub,h,mul_div_cancel₀ _ n] at v

end QIso.Supplement.RankOne
