import Supplement.Ovoid.Group
import Mathlib.Tactic.FieldSimp

/-!
# A two-point invariant of a one-point extension

The affine quantity need not be a metric. The formulas only
require exact invariance under translations and the indicated
multipliers under dilations and reversal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Perm Subgroup
universe v
variable {X A : Type v} [Zero X] [Group A]

namespace Ovoid
variable {C : Ovoid X A} {K : Type v} [Field K]

structure Pairing (C : Ovoid X A) (K : Type v) [Field K] where
  norm : X → K
  gap : X → X → K
  zero : ∀ {p}, norm p = 0 ↔ p = 0
  left : ∀ p, gap 0 p = norm p
  right : ∀ p, gap p 0 = norm p
  shifts : ∀ p x y, gap (C.shift p x) (C.shift p y) = gap x y
  scales : ∀ a, ∃ c : K, c ≠ 0 ∧ ∀ p q, gap (C.stretch a p) (C.stretch a q) = c * gap p q
  reciprocal : ∀ p, norm (C.reverse p) = (norm p)⁻¹
  inversion : ∀ {p q}, p ≠ 0 → q ≠ 0 →
    gap (C.reverse p) (C.reverse q) = ((norm p)⁻¹ * (norm q)⁻¹) * gap p q

namespace Pairing
variable (B : C.Pairing K)

def kernel : Option X → Option X → K
  | none,none => 0
  | none,some _ => 1
  | some _,none => 1
  | some p,some q => B.gap p q

theorem root_kernel (p : X) (x y : Option X) :
    B.kernel (C.root p x) (C.root p y) = B.kernel x y := by
  obtain _|a := x <;> obtain _|b := y <;> try rfl
  exact B.shifts p a b

def factor : Option X → K
  | none => 1
  | some p => if p = 0 then 1 else (B.norm p)⁻¹

theorem factor_ne (x : Option X) : B.factor x ≠ 0 := by
  obtain _|p := x
  · exact one_ne_zero
  by_cases z : p = 0 <;> simp [factor,B.zero,z]

theorem flip_kernel (x y : Option X) :
    B.kernel (C.flip x) (C.flip y) = B.factor x * B.factor y * B.kernel x y := by
  have z : B.norm 0 = 0 := B.zero.mpr rfl
  obtain _|p := x <;> obtain _|q := y
  · simp [kernel,factor,B.left,z]
  · by_cases n : q = 0
    · simp [n,kernel,factor]
    simp [C.flip_apply n,kernel,factor,n,B.left,B.reciprocal]
  · by_cases n : p = 0
    · simp [n,kernel,factor]
    simp [C.flip_apply n,kernel,factor,n,B.right,B.reciprocal]
  by_cases n : p = 0
  · by_cases m : q = 0
    · simp [n,m,kernel,factor,B.left,z]
    simp [n,m,C.flip_apply m,kernel,factor,B.left,B.zero]
  by_cases m : q = 0
  · simp [n,m,C.flip_apply n,kernel,factor,B.right,B.zero]
  simp only [C.flip_apply n,C.flip_apply m,kernel,B.inversion n m]
  simp [factor,n,m]

def Preserves (g : Perm (Option X)) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ f : Option X → K, (∀ x, f x ≠ 0) ∧
    ∀ x y, B.kernel (g x) (g y) = c * (f x * f y) * B.kernel x y

theorem invariant {g : Perm (Option X)} (m : g ∈ C.group) : B.Preserves g := by
  induction m using Subgroup.closure_induction with
  | mem g m =>
    rcases m with ((⟨p,rfl⟩|⟨a,rfl⟩)|w)
    · exact ⟨1,one_ne_zero,fun _ => 1,fun _ => one_ne_zero,fun x y => by simp [B.root_kernel]⟩
    · obtain ⟨d,h,r⟩ := B.scales a
      refine ⟨d,h,fun x => if x = none then d⁻¹ else 1,?_,?_⟩
      · rintro (_|p) <;> simp [h]
      rintro (_|p) (_|q) <;> simp [kernel,h,r]
    · rw [show g = C.flip from w]
      exact ⟨1,one_ne_zero,_,B.factor_ne,fun x y => by rw [one_mul,B.flip_kernel]⟩
  | one => exact ⟨1,one_ne_zero,fun _ => 1,fun _ => one_ne_zero,fun x y => by simp⟩
  | mul g h _ _ a b =>
    obtain ⟨c,n,f,l,r⟩ := a
    obtain ⟨d,m,k,j,s⟩ := b
    refine ⟨c*d,mul_ne_zero n m,fun x => f (h x)*k x,
      fun x => mul_ne_zero (l _) (j _),fun x y => ?_⟩
    rw [mul_apply,mul_apply,r,s]
    ring
  | inv g _ a =>
    obtain ⟨c,n,f,l,r⟩ := a
    refine ⟨c⁻¹,inv_ne_zero n,fun x => (f (g⁻¹ x))⁻¹,
      fun x => inv_ne_zero (l _),fun x y => ?_⟩
    have e := r (g⁻¹ x) (g⁻¹ y)
    rw [apply_inv_self,apply_inv_self] at e
    rw [e]
    field_simp [l]

end Pairing

end Ovoid

end QIso.Supplement
