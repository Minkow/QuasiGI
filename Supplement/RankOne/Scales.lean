import Supplement.RankOne.Flip
import Supplement.PolarPair.Nonzero

/-!
# Ratios of exchange parameters

At a nonzero anisotropic parameter every central translate of
the coefficient gives an exchange. If the involution is nontrivial,
the ratio of two such coefficients can be prescribed outside the
fixed field.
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
variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0

theorem exchange_family (p : 0 < finrank K C.W) (b : Anisotropic C)
    (r : FixedPair.Enough O.s) :
    ∃ t, ∀ a, PolarPair.Admits O a → ∃ g, Flips P₀ g (t + a) := by
  letI := finrank_pos_iff.mp p
  obtain ⟨z,n⟩ := exists_ne (0 : C.W)
  obtain ⟨f,m,t,s⟩ := SmallRank.slide (reverse P₀) (lt_trans (by decide) r) (F_tail C 0 z)
    (show O.B ((-O.s.η) • L) (tail C z) = 0 by rw [O.B.scale_left,E_tail,mul_zero])
  refine ⟨t,fun a k => ?_⟩
  obtain ⟨h,j,u⟩ := long_at (reverse P₀) r k
  have v : Slide O R (tail C z) (t+a) (f*h) := by
    have e := s.mul u.slide (singF C 0) (F_tail C 0 z) (O.B.zero_right _)
    rwa [add_zero,O.B.zero_right,mul_zero,add_zero] at e
  have y := (Recognition.Derived O).mul_mem m j
  have nz := tail_coefficient b n (singE C 0) (by rw [FE,if_pos rfl]; exact one_ne_zero)
    (E_tail C 0 z) v y
  apply turn P₀ r ((singE C 0).image (Recognition.inside O y)) _ _ nz
  · change O.B R _ = _
    rw [v,Recognition.step,FE,if_pos rfl,O.B.flip_zero (E_tail C 0 z),mul_zero,zero_smul,
      add_zero,one_smul,mul_one,O.B.add,O.B.add,FE,if_pos rfl,F_tail,O.B.scale,FF,
      mul_zero,add_zero,add_zero]
  change O.B L _ = _
  rw [v,Recognition.step,FE,if_pos rfl,O.B.flip_zero (E_tail C 0 z),mul_zero,zero_smul,
    add_zero,one_smul,mul_one,O.B.add,O.B.add,EE,E_tail,zero_add,zero_add,O.B.scale,EF,if_pos rfl]

omit [Finite K] [Finite V] in
theorem prescribe_ratio (p : O.s.σ a ≠ a) (n : d ≠ 0) (m : PolarPair.Admits O d) (t : K) :
    ∃ x y, PolarPair.Admits O x ∧ PolarPair.Admits O y ∧ t+x = a*(t+y) := by
  obtain ⟨x,y,f,k,e⟩ := decompose O.s.invol p ((a-1)*t/d)
  refine ⟨_,_,times m f,times m (a := -y) (by rw [map_neg,k]),?_⟩
  have h := (eq_div_iff n).mp e
  linear_combination h

theorem exchange_point (p : 0 < finrank K C.W) (b : Anisotropic C)
    (r : FixedPair.Enough O.s) :
    ∃ g d, Flips P₀ g d := by
  obtain ⟨t,l⟩ := exchange_family C p b r
  exact ⟨_,_,(l 0 (admissible_zero _)).choose_spec⟩

end QIso.Supplement.RankOne
