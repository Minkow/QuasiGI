import Supplement.FixedPair.Rays
import Supplement.LinearPair.Cycle
import Supplement.PolarPair.Rotation

/-!
# Linear generation from one fixed-field line

On a directed triangle, two applications of the commutator
formula multiply the coefficients. The composite produces the
original coefficient times a weighted cube. On two positions
replace the commutator by the upper triangular word.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
variable {N : Type} [Fintype N] [DecidableEq N] {i j k : N}
  {H : Subgroup (SpecialLinearGroup N K)} {g : SpecialLinearGroup N K}

theorem Ray.go {e : i ≠ j} (r : Ray s H e a)
    {σ : Equiv.Perm N} {f : N → Kˣ} (c : SL.Signed g σ f) (m : g ∈ H) :
    Ray s H (σ.injective.ne e) ((f i : K)*a/(f j : K)) := by
  intro x p
  have h := H.mul_mem (H.mul_mem m (r x p)) (H.inv_mem m)
  rw [←MulAut.conj_apply,c.move,←mul_assoc] at h
  rwa [div_mul_eq_mul_div]

theorem Ray.path {ij : i ≠ j} {jk : j ≠ k} (ik : i ≠ k) {b : K}
    (r : Ray s H ij a) (t : Ray s H jk b) : Ray s H ik (a*b) := by
  intro x p
  rw [mul_assoc,←BlockTest.across ik ij jk,commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem r.start (t _ p)) (H.inv_mem r.start)) (H.inv_mem (t _ p))

theorem Ray.triangle {ij : i ≠ j} {jk : j ≠ k} (ki : k ≠ i) {b c : K}
    (r : Ray s H ij a) (t : Ray s H jk b) (u : Ray s H ki c)
    (n : a ≠ 0) (m : s.σ (a*b*c) ≠ a*b*c) : ∀ x : K, move K ij x ∈ H := by
  have h := Ray.path ij (Ray.path ki.symm r t) (Ray.path jk.symm u r)
  apply r.expand n m
  rw [show a*(a*b*c) = a*b*(c*a) by ring]
  exact h

theorem weighted [Finite K] (r : Enough s) (z : K) (d : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ (Twisted s → s.σ (z*a^3) ≠ z*a^3) := by
  by_cases h : Twisted s
  · by_cases t : s.σ z = z
    · obtain ⟨a,m⟩ := cube h (lt_trans (by decide : 1 < 2) r)
      refine ⟨a,fun l => m (by rw [l,zero_pow (by decide : 3 ≠ 0),map_zero]),fun _ => ?_⟩
      rw [map_mul,t]
      exact fun e => m (mul_left_cancel₀ d e)
    exact ⟨1,one_ne_zero,fun _ => by rw [one_pow,mul_one]; exact t⟩
  exact ⟨1,one_ne_zero,fun t => (h t).elim⟩

end QIso.Supplement.FixedPair
