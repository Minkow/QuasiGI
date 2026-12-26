import Supplement.LinearPair.Squares
import Supplement.SmallRank.Difference

/-!
# One generator for the fixed-field diagonals

The square of a diagonal lies in the derived subgroup. The
squares of scalars in the fixed field span it additively, also
when the characteristic is two.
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

theorem decompose {σ : K ≃+* K} (inv : ∀ t, σ (σ t) = t)
    (h : σ a ≠ a) (c : K) : ∃ x y, σ x = x ∧ σ y = y ∧ x + y*a = c := by
  let y := (σ c - c)/(σ a - a)
  have r : y * (σ a - a) = σ c - c := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have f : σ y = y := by
    unfold y
    rw [map_div₀,map_sub,map_sub,inv,inv,←neg_sub (σ c) c,←neg_sub (σ a) a,neg_div_neg_eq]
  refine ⟨c-y*a,y,?_,f,sub_add_cancel _ _⟩
  rw [map_sub,map_mul,f]
  linear_combination -r

theorem squares [Finite K] (σ : K ≃+* K) (r : K) (f : σ r = r) :
    ∃ x y : K, σ x = x ∧ σ y = y ∧ x^2-y^2 = r := by
  let F := RingHom.eqLocusField σ.toRingHom (RingHom.id K)
  obtain ⟨x,y,h⟩ := SL.difference (⟨r,f⟩ : F)
  exact ⟨x,y,x.property,y.property,congrArg Subtype.val h⟩

def Axes (P : Pair O) (H : Subgroup (V ≃ₗ[K] V)) :=
  ∀ a : Kˣ, O.s.σ a = (a : K) → axis P (a^2) ∈ H

theorem axes_of_generator (P : Pair O) {x : fixedUnits O.s}
    (r : ∀ z, z ∈ Submonoid.powers x) (m : axis P (x.val^2) ∈ H) : Axes P H := by
  intro y p
  let z : fixedUnits O.s := ⟨y,(divU_iff _ _).mpr p⟩
  obtain ⟨n,e⟩ := r z
  change x^n = z at e
  have b := H.pow_mem m n
  change axis P (x.val^2)^n ∈ H at b
  rw [←map_pow,←pow_mul,mul_comm,pow_mul,←Subgroup.coe_pow,e] at b
  exact b

theorem negative [Finite V] (s : Singular O P.u) (m : HasSlide H O P.u w)
    (p : O.B P.u w = 0) : HasSlide H O P.u (-w) := by
  obtain ⟨g,t,d,b⟩ := m
  have u : O.B P.u (-w) = 0 := by rw [←neg_one_smul K w,O.B.scale,p,mul_zero]
  have k : Slide O P.u (-w+w) 0 1 := by rw [neg_add_cancel]; exact (zero_long _ _).slide
  exact ⟨_,H.mul_mem H.one_mem (H.inv_mem t),divide s u p k b⟩

theorem Axes.multiply [Finite V] [Finite K] (l : Axes P H)
    (u : O.B P.u w = 0) (v : O.B P.v w = 0) (m : HasSlide H O P.u w)
    (f : O.s.σ a = a) : HasSlide H O P.u (a • w) := by
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  have y (c : K) (b : O.s.σ c = c) : HasSlide H O P.u ((c^2) • w) := by
    by_cases n : c = 0
    · rw [n,zero_pow (by decide : 2 ≠ 0),zero_smul]
      exact ⟨1,H.one_mem,0,(zero_long _ _).slide⟩
    let x := Units.mk0 c n
    have k : O.s.σ ((x^2 : Kˣ) : K) = c^2 := by rw [Units.val_pow_eq_pow_val,map_pow]; exact congrArg (·^2) b
    obtain ⟨g,t,d,r⟩ := m.conj (l x b) (LowPolar.preserve P (x^2) (by rw [k,Units.val_pow_eq_pow_val]; rfl))
    rw [LowPolar.first,axis_perp P _ _ u v] at r
    have h := r.scale
    rw [k] at h
    exact ⟨_,t,_,h⟩
  obtain ⟨x,z,p,q,r⟩ := squares O.s.σ a f
  rw [←r,sub_smul,sub_eq_add_neg]
  have i : O.B P.u ((z^2) • w) = 0 := by rw [O.B.scale,u,mul_zero]
  exact (y x p).add (negative s (y z q) i) s (by rw [O.B.scale,u,mul_zero])
    (by rw [←neg_one_smul K ((z^2) • w),O.B.scale,i,mul_zero])

end QIso.Supplement.RankOne
