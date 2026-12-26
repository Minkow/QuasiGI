import Supplement.RankOne.Flip
import Supplement.FixedPair.Axis

/-!
# Recovering a translation from an exchange and a diagonal

Keep the product of a positive translation and an exchange.
Conjugating a fixed-field diagonal by the product and cancelling
the inverse diagonal recovers the translation parameter up to
a nonzero fixed factor. The central coefficient is immaterial.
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

variable {g h : V ≃ₗ[K] V} {x y z : V} {b c : K}
  [Finite K] [Finite V]
omit [Finite V] [Finite K] in
theorem reverse_axis (P : Pair O) (t : Kˣ) :
    axis (reverse P) t = axis P t⁻¹ := by
  have p : axis (reverse P) t P.u = ((t⁻¹ : Kˣ) : K) • P.u := by
    apply (smul_right_injective V (neg_ne_zero.mpr (eta_ne O)))
    have e := LowPolar.second (reverse P) t
    change axis (reverse P) t (-O.s.η • P.u) = _ • (-O.s.η • P.u) at e
    rwa [map_smul,smul_comm] at e
  have q : axis (reverse P) t P.v = (t : K) • P.v := LowPolar.first _ _
  ext x
  obtain ⟨⟨v,z⟩,rfl⟩ := P.part.split.surjective x
  have a : O.B P.u z.val = 0 := by
    have u := (P.part.orth _).mp z.property (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) z.val = 0 at u
    rwa [one_smul,zero_smul,add_zero] at u
  have b : O.B P.v z.val = 0 := by
    have u := (P.part.orth _).mp z.property (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) z.val = 0 at u
    rwa [one_smul,zero_smul,zero_add] at u
  have j := axis_perp (reverse P) t z.val b
    (by change O.B (-O.s.η • P.u) _ = 0; rw [O.B.scale_left,a,mul_zero])
  rw [P.part.apply]
  change axis (reverse P) t (v.1 • P.u + v.2 • P.v + z.val) = axis P t⁻¹ (v.1 • P.u + v.2 • P.v + z.val)
  simp only [map_add,map_smul,p,q,j,LowPolar.first,LowPolar.second,axis_perp P _ _ a b,inv_inv]

omit [Finite V] [Finite K] in
theorem Flips.exchange (m : Flips P g d) (t : Kˣ) :
    g * axis P t = axis P t⁻¹ * g := by
  obtain ⟨r,n,k,b,j,v⟩ := m
  have h := neg_ne_zero.mpr (eta_ne O)
  have w : g P.v = (b / -O.s.η) • (reverse P).v := by
    change g P.v = _ • (-O.s.η • P.u)
    rw [smul_smul,div_mul_cancel₀ _ h,v]
  rw [←reverse_axis]
  exact FixedPair.transport P (reverse P) (Recognition.inside O r) k w n (div_ne_zero j h) t

omit [Finite V] [Finite K] in
theorem Flips.moves (m : Flips P g d) (l : Slide O P.u w a h)
    (q : O.B P.u w = 0) : O.B P.u ((h*g) P.u) ≠ 0 := by
  rw [LinearEquiv.mul_apply,m.2.2.1,l,Recognition.step,O.B.add,O.B.add,
    O.B.add,O.B.scale,P.uv,O.B.scale,q,O.B.scale,P.uu,O.B.scale,O.B.scale,P.uu,
    mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero]
  exact mul_ne_zero m.2.1 (neg_ne_zero.mpr (eta_ne O))

omit [Finite V] [Finite K] in
theorem Flips.comparison (m : Flips P g d) (v : h*g ∈ H)
    {t : Kˣ} (b : axis P t ∈ H) :
    h * (axis P t * h * (axis P t)⁻¹)⁻¹ ∈ H := by
  have l := H.mul_mem (H.mul_mem (H.mul_mem v (H.inv_mem b)) (H.inv_mem v)) (H.inv_mem b)
  rw [mul_assoc h g,←map_inv,m.exchange,inv_inv,mul_inv_rev,←mul_assoc,←mul_assoc,
    mul_inv_cancel_right,map_inv] at l
  rwa [mul_inv_rev,inv_inv,mul_inv_rev,←mul_assoc,←mul_assoc]

theorem Flips.recover (m : Flips P g d) (r : FixedPair.Enough O.s) (v : h*g ∈ H)
    (l : Slide O P.u w a h) (p : O.B P.u w = 0) (q : O.B P.v w = 0)
    (z : Axes P H) : HasSlide H O P.u w := by
  obtain ⟨x,k⟩ := FixedPair.square_unit r
  let t := x.val^2
  have u : O.s.σ t = (t : K) := by
    unfold t
    rw [Units.val_pow_eq_pow_val,map_pow,FixedPair.unit_fixed]
  have e := l.conj (preserve P t u)
  rw [LowPolar.first,axis_perp P t w p q] at e
  have f := e.scale
  rw [u] at f
  let y := 1 - (t : K)
  have n : y ≠ 0 := by
    unfold y t
    rw [Units.val_pow_eq_pow_val]
    exact sub_ne_zero.mpr k.symm
  have j : O.s.σ y⁻¹ = y⁻¹ := by unfold y; rw [map_inv₀,map_sub,u,map_one]
  have b : Slide O P.u (y • w + (t : K) • w) a h := by
    rw [←add_smul,show y + (t : K) = 1 from sub_add_cancel _ _,one_smul]
    exact l
  have i := divide (show Singular O P.u from ⟨P.uu,P.qu⟩)
    (by rw [O.B.scale,p,mul_zero]) (by rw [O.B.scale,p,mul_zero]) b f
  have c : HasSlide H O P.u (y • w) :=
    ⟨_,m.comparison v (z x.val (FixedPair.unit_fixed x)),i⟩
  have s := z.multiply (by rw [O.B.scale,p,mul_zero]) (by rw [O.B.scale,q,mul_zero]) c j
  rwa [inv_smul_smul₀ n] at s

end QIso.Supplement.RankOne
