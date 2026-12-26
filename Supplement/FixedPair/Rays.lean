import Supplement.FixedPair.Word

/-!
# Expanding a line of shear parameters

A triangular element with a nonfixed square diagonal makes a
second independent line available. Together the two lines give
the full field of parameters.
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

def Ray (s : Shape K) (H : Subgroup (SpecialLinearGroup N K)) (e : i ≠ j) (a : K) :=
  ∀ t : K, s.σ t = t → move K e (a*t) ∈ H

variable {e : i ≠ j}

theorem Ray.start (r : Ray s H e a) : move K e a ∈ H := by
  simpa only [mul_one] using r 1 (map_one _)

theorem Ray.expand (r : Ray s H e a) (n : a ≠ 0) (m : s.σ z ≠ z)
    (t : Ray s H e (a*z)) : ∀ x : K, move K e x ∈ H := by
  intro x
  obtain ⟨b,c,p,q,u⟩ := RankOne.decompose s.invol m (x/a)
  have h := H.mul_mem (r b p) (t c q)
  rw [Steinberg.add_move,show a*b+a*z*c = a*(b+c*z) by ring,u,mul_div_cancel₀ _ n] at h
  exact h

theorem Ray.ordinary (r : Ray s H e a) (n : a ≠ 0) (f : ¬ Twisted s) :
    ∀ x : K, move K e x ∈ H := by
  unfold Twisted at f
  push_neg at f
  intro x
  simpa only [mul_div_cancel₀ _ n] using r _ (f (x/a))

theorem Ray.negative (r : Ray s H e a) : Ray s H e (-a) := by
  intro x f
  rw [neg_mul,←mul_neg]
  exact r _ (by rw [map_neg,f])

theorem Ray.both [Finite K] (h : Enough s)
    (r : Ray s H e a) (t : Ray s H e.symm a) (m : s.σ (a^2) ≠ a^2) :
    ∀ x : K, move K e x ∈ H := by
  obtain ⟨u,v,w,D,i,j,k,p,q,f⟩ := parameters m h
  obtain ⟨b,c,l⟩ := triangular e p q
  have z : word e a u v w ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem t.start r.start) (t u i)) (r v j)) (t w k)
  apply r.expand (fun h => m (by rw [h,sq,zero_mul,map_zero])) f
  intro x g
  rw [mul_comm a,mul_assoc,←H.mul_mem_cancel_left z,l.scale]
  exact H.mul_mem (r x g) z

end QIso.Supplement.FixedPair
