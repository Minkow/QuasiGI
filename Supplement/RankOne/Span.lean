import Supplement.RankOne.Squares
import Supplement.SmallRank.Ready
import Supplement.PolarPair.Nonzero

/-!
# Two vector parameters over the fixed field

For the identity involution the complementary space has at
most two dimensions. With a nonidentity involution its dimension
over the given field is one. Write out the two fixed-field
coefficients so that the same generation argument works in
either characteristic.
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

variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0

def Fills (u v : C.W) : Prop :=
  ∀ H : Subgroup (V ≃ₗ[K] V), Axes P₀ H →
    HasSlide H O L (tail C u) → HasSlide H O L (tail C v) →
      ∀ b, tail C b ∈ growth H (singE C 0)

theorem fills [Finite K] [Finite V] (few : finrank K C.W ≤ 2)
    (tight : Twisted O.s → finrank K C.W = 1) : ∃ u v, Fills C u v := by
  by_cases t : Twisted O.s
  · letI : FiniteDimensional K C.W := Module.Finite.of_finite
    have one := tight t
    haveI := finrank_pos_iff.mp (show 0 < finrank K C.W by omega)
    obtain ⟨b,n⟩ := exists_ne (0 : C.W)
    obtain ⟨a,h⟩ := t
    have m : (K ∙ b) = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton n).trans one.symm)
    refine ⟨b,a • b,fun H l u v z => ?_⟩
    let U := growth H (singE C 0)
    have p : tail C b ∈ U := by
      refine ⟨E_tail C _ _,fun c => ?_⟩
      obtain ⟨x,y,r,s,e⟩ := decompose O.s.invol h c
      have i := l.multiply (E_tail C 0 b) (F_tail C 0 b) u r
      have j := l.multiply (E_tail C 0 (a • b)) (F_tail C 0 (a • b)) v s
      rw [←e,add_smul,←smul_smul,←map_smul (tail C) a]
      exact i.add j (singE C 0) (by simp only [planePair,O.B.scale,E_tail,mul_zero])
        (by simp only [planePair,O.B.scale,E_tail,mul_zero])
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp (show z ∈ (K ∙ b) by rw [m]; trivial)
    rw [map_smul]
    exact U.smul_mem c p
  unfold Twisted at t
  push_neg at t
  obtain ⟨b,p⟩ := padding C few
  refine ⟨b 0,b 1,fun H l u v => p (growth H (singE C 0)) ?_⟩
  intro i
  have z : HasSlide H O L (tail C (b i)) := by
    fin_cases i
    · exact u
    exact v
  exact ⟨E_tail C _ _,fun c => l.multiply (E_tail C 0 _) (F_tail C 0 _) z (t c)⟩

end QIso.Supplement.RankOne
