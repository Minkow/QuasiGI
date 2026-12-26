import Supplement.FixedPair.Shear

/-!
# Extraction and division by a fixed scalar

A shear times a signed permutation conjugates the first diagonal
to a shear times the second diagonal. Comparing with one more
conjugate cancels the second diagonal. All scalars divided out
in the recovery are nonzero elements of the fixed field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}

open RankOne
variable {A : SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)}
  {f : Fin n → Kˣ} {e : i ≠ σ i}

theorem extract (b : SL.Signed A σ f) (y : O.s.σ t = (t : K)) (m : D C i t ∈ H)
    (h : X C e a * linear C A ∈ H) :
    X C e (((t : K)-1)*(1-(t : K)⁻¹)*a) ∈ H := by
  have q := H.mul_mem (H.mul_mem h m) (H.inv_mem h)
  rw [mul_inv_rev,mul_assoc _ (linear C A),signed b,←mul_assoc,←mul_assoc,
    mul_inv_cancel_right,neg,mul_assoc,right C e y,←mul_assoc,add] at q
  have z := H.mul_mem (H.mul_mem m q) (H.inv_mem m)
  rw [←mul_assoc,left C e y,mul_assoc _ (D C i t), (commute C e y).eq,
    ←mul_assoc,mul_inv_cancel_right] at z
  convert divided C e z q using 2
  ring

theorem square_unit [Finite K] (r : Enough s) :
    ∃ x : fixedUnits s, (x.val : K)^2 ≠ 1 := by
  obtain ⟨x,p⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := fixedUnits s)
  have n : (x.val : K)^2 ≠ 1 := by
    intro z
    have u : x^2 = 1 := Subtype.ext (Units.ext (by
      rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val,z]; rfl))
    exact r.not_ge (p.ge.trans (orderOf_le_of_pow_eq_one (by decide) u))
  exact ⟨x,n⟩

theorem ray [Finite K] (b : SL.Signed A σ f) (r : Enough O.s)
    (m : Axes (planePair C i) H) (h : X C e a * linear C A ∈ H) :
    Ray O.s (H.comap (linear C)) e a := by
  obtain ⟨x,n⟩ := square_unit r
  let t := x.val^2
  let d := ((t : K)-1)*(1-(t : K)⁻¹)
  have f : O.s.σ t = (t : K) := by rw [show t = x.val ^ 2 from rfl,Units.val_pow_eq_pow_val,map_pow,unit_fixed]
  have o : (t : K) ≠ 1 := by rw [show t = x.val ^ 2 from rfl,Units.val_pow_eq_pow_val]; exact n
  have l : d ≠ 0 := mul_ne_zero (sub_ne_zero.mpr o)
    (sub_ne_zero.mpr ((inv_ne_one.mpr o).symm))
  have p : X C e (d*a) ∈ H := extract b f (m _ (unit_fixed x)) h
  have sq (u : K) (k : O.s.σ u = u) : X C e (u^2*(d*a)) ∈ H := by
    by_cases z : u = 0
    · rw [z,sq,zero_mul,zero_mul,X,LinearPair.zero,map_one]
      exact H.one_mem
    let v := Units.mk0 u z
    have w : O.s.σ ((v^2 : Kˣ) : K) = ((v^2 : Kˣ) : K) := by
      rw [Units.val_pow_eq_pow_val,map_pow]; exact congrArg (·^2) k
    have j : D C i (v^2) ∈ H := m v k
    have y := H.mul_mem (H.mul_mem j p) (H.inv_mem j)
    rw [left C e w,mul_inv_cancel_right,Units.val_pow_eq_pow_val] at y
    exact y
  intro c fc
  have k : O.s.σ (c/d) = c/d := by unfold d; rw [map_div₀,fc,map_mul,map_sub,map_one,map_sub,map_one,map_inv₀,f]
  obtain ⟨u,v,i,j,q⟩ := squares _ _ k
  have p := subtract C e (sq u i) (sq v j)
  rwa [←sub_mul,q,←mul_assoc,div_mul_cancel₀ _ l,mul_comm c] at p

end QIso.Supplement.FixedPair
