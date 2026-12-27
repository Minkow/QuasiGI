import Supplement.Ree.Pairing
import Supplement.Ree.Binomial

/-!
# The two axes in the affine chart

Pairing against the second and third axes recovers the five
affine coordinates. In particular it detects prime-field
linearity and the restriction to two Frobenius coefficients.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

def Y (t : K) : Triple K := (0,t,0)
def Z (t : K) : Triple K := (0,0,t)

theorem form_comm (p q : Triple K) : form S p q = form S q p := by unfold form; ring

theorem form_y (p : Triple K) (t : K) :
    form S p (Y t) = p.2.1 * S.σ t + u S p * t := by
  have l : v S (Y t) = 0 := by simp [v,Y]
  have m : u S (Y t) = S.σ t := by simp [u,Y]
  rw [form,l,m]
  simp [Y]

theorem form_z (p : Triple K) (t : K) :
    form S p (Z t) = -(p.1 * S.σ t + p.2.2 * t) := by
  have l : v S (Z t) = -S.σ t := by simp [v,Z]
  have m : u S (Z t) = 0 := by simp [u,Z]
  rw [form,l,m,two]
  simp only [Z]
  ring

theorem form_x (p : Triple K) :
    form S p (1,0,0) = -p.1 + v S p - p.2.1 := by
  have l : v S (1,0,0) = -1 := by simp [v]
  have m : u S (1,0,0) = -1 := by simp [u]
  rw [form,l,m]
  dsimp
  ring

def Line (L : K → Triple K) : Prop := ∀ p, Binomial S (fun t => form S (L t) p)

theorem axis_y : Line S Y := by
  intro p
  exact ⟨_,_,fun t => (form_comm S (Y t) p).trans (form_y S p t)⟩

theorem axis_z : Line S Z := by
  intro p
  exact ⟨-p.1,-p.2.2,fun t => by simp only [form_comm S (Z t),form_z]; ring⟩

theorem Scales.line {S : Twist K} {f : Perm (Triple K)} {d : K} (s : Scales S f d)
    {L : K → Triple K} (l : Line S L) : Line S (fun t => f (L t)) := by
  intro p
  obtain ⟨r,rfl⟩ := f.surjective p
  simpa only [s.polar] using (l r).scale d

namespace Line
variable {S} {L : K → Triple K} [Finite K] (l : Line S L)
include l

theorem outer : Binomial S (fun t => (L t).1) ∧ Binomial S (fun t => (L t).2.2) := by
  apply Binomial.coordinates
  intro x
  simpa only [form_z,neg_one_mul,neg_neg] using (l (Z x)).scale (-1)

theorem inner : Binomial S (fun t => (L t).2.1) ∧ Binomial S (fun t => u S (L t)) := by
  apply Binomial.coordinates
  intro x
  simpa only [form_y] using l (Y x)

theorem negative_v (t : K) : v S (L (-t)) = -v S (L t) := by
  have r := (l (1,0,0)).neg t
  simp only [form_x] at r
  have a : (L (-t)).1 = -(L t).1 := l.outer.1.neg t
  have b : (L (-t)).2.1 = -(L t).2.1 := l.inner.1.neg t
  rw [a,b] at r
  linear_combination r

end Line

end QIso.Supplement.Ree
