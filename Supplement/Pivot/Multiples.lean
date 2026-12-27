import Supplement.SmallDegree.Prime
import Supplement.PolarPair.Growth

/-!
# Prime-field multiples of translation parameters

Addition of parameters suffices over a prime field. The scalar
component of a product is allowed to vary freely.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Pivot
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y w u v' : V} {t d c : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

theorem multiples (s : Singular O x) (p : O.B x w = 0) (b : HasSlide H O x w)
    (n : ℕ) : HasSlide H O x ((n : K) • w) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_smul]
    exact ⟨1,H.one_mem,0,(zero_long _ _).slide⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul]
    exact ih.add b s (by rw [O.B.scale,p,mul_zero]) p

theorem prime (a : (Nat.card K).Prime) (s : Singular O x) (p : O.B x w = 0)
    (b : HasSlide H O x w) : w ∈ growth H s := by
  refine ⟨p,fun z => ?_⟩
  obtain ⟨n,rfl⟩ := SmallDegree.prime_cast a z
  exact multiples s p b n

theorem long_sum (s : Singular O x) (b : HasLong H O x t)
    (n : ℕ) : HasLong H O x ((n : K)*t) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨1,H.one_mem,zero_long _ _⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    obtain ⟨f,u,v⟩ := ih
    obtain ⟨g,m,l⟩ := b
    exact ⟨_,H.mul_mem u m,v.add l s⟩

end QIso.Supplement.Pivot
