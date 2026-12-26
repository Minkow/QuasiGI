import Supplement.Rotation.Braid
import Supplement.FixedPair.Choose

/-!
# A word in two opposite shear groups

A product of five shears is upper triangular on the indicated
two coordinates. We retain its action on all remaining
coordinates and verify the diagonal product directly.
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

def word (e : i ≠ j) (a u v w : K) :=
  move K e.symm a * move K e a * move K e.symm (a*u) * move K e (a*v) *
    move K e.symm (a*w)

structure Upper (e : i ≠ j) (g : SpecialLinearGroup N K) (b c D : K) : Prop where
  fst : ∀ x : N → K, (g • x) i = b*x i+c*x j
  snd : ∀ x : N → K, (g • x) j = D*x j
  rest : ∀ x : N → K, ∀ k, k ≠ i → k ≠ j → (g • x) k = x k
  det : b*D = 1

open Rotation
theorem triangular (e : i ≠ j) {u v w D : K}
    (p : D = 1+a^2 + a^2*v*(1+u*(1+a^2)))
    (r : 1+u*(1+a^2)+w*D = 0) :
    ∃ b c, Upper e (word e a u v w) b c D := by
  let t := 1+v*(1+a^2*u)
  refine ⟨1+a^2*u+a^2*w*t,a*t,?_,?_,?_,?_⟩
  · intro x
    simp only [word,MulAction.mul_smul,pivot,outside _ _ _ e,outside _ _ _ e.symm,t]
    ring
  · intro x
    simp only [word,MulAction.mul_smul,pivot,outside _ _ _ e,outside _ _ _ e.symm]
    linear_combination a * x i * r - (x j + a*w*x i) * p
  · intro x k y z
    simp only [word,MulAction.mul_smul,outside _ _ _ y,outside _ _ _ z]
  unfold t
  linear_combination a^2 * (1+v*(1+a^2*u)) * r + (1+a^2*u) * p

theorem Upper.scale {e : i ≠ j} {b c D : K} (u : Upper e g b c D) (a : K) :
    g * move K e (D^2*a) = move K e a * g := by
  apply Special.columns
  intro l
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext k
  by_cases m : k = i
  · subst k
    rw [u.fst,pivot,pivot,outside _ _ _ e.symm,u.fst,u.snd]
    linear_combination D * a * (Special.axis K l j) * u.det
  rw [outside _ _ _ m]
  by_cases n : k = j
  · subst k
    rw [u.snd,u.snd,outside _ _ _ e.symm]
  rw [u.rest _ _ m n,u.rest _ _ m n,outside _ _ _ m]

end QIso.Supplement.FixedPair
