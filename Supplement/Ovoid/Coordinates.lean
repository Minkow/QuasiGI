import Supplement.RootAction.Chart

/-!
# Root translations, dilations and a reciprocal map

These data define permutations of the one-point extension of a
chart. No condition on the point stabilizer is included.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Perm Subgroup
universe v
variable {X A : Type v} [Zero X] [Group A]

structure Ovoid (X A : Type v) [Zero X] [Group A] where
  shift : X → X → X
  opposite : X → X
  stretch : A → X → X
  reverse : X → X
  shift_zero : ∀ p, shift p 0 = p
  zero_shift : ∀ p, shift 0 p = p
  shift_opposite : ∀ p, shift p (opposite p) = 0
  opposite_shift : ∀ p, shift (opposite p) p = 0
  shift_assoc : ∀ p q r, shift p (shift q r) = shift (shift p q) r
  stretch_one : ∀ p, stretch 1 p = p
  stretch_zero : ∀ a, stretch a 0 = 0
  stretch_mul : ∀ a b p, stretch a (stretch b p) = stretch (a*b) p
  stretch_shift : ∀ a p q, stretch a (shift p q) = shift (stretch a p) (stretch a q)
  faithful : Function.Injective stretch
  reverse_ne : ∀ {p}, p ≠ 0 → reverse p ≠ 0
  reverse_twice : ∀ p, reverse (reverse p) = p
  reverse_stretch : ∀ a p, reverse (stretch a p) = stretch a⁻¹ (reverse p)

namespace Ovoid
variable (C : Ovoid X A)

def root (p : X) : Perm (Option X) :=
  optionCongr ⟨C.shift p,C.shift (C.opposite p),
    fun q => by rw [C.shift_assoc,C.opposite_shift,C.zero_shift],
    fun q => by rw [C.shift_assoc,C.shift_opposite,C.zero_shift]⟩

@[simp] theorem root_top (p : X) : C.root p none = none := rfl
@[simp] theorem root_apply (p q : X) : C.root p (some q) = some (C.shift p q) := rfl

theorem root_injective : Function.Injective C.root := by
  intro p q e
  simpa [C.shift_zero] using DFunLike.congr_fun e (some 0)

@[simp] theorem root_zero : C.root 0 = 1 := by
  apply Equiv.ext
  rintro (_|p) <;> simp [C.zero_shift]

theorem root_mul (p q : X) : C.root p * C.root q = C.root (C.shift p q) := by
  apply Equiv.ext
  rintro (_|p) <;> simp [C.shift_assoc]

theorem root_inv (p : X) : (C.root p)⁻¹ = C.root (C.opposite p) :=
  inv_eq_of_mul_eq_one_right (by rw [root_mul,C.shift_opposite,root_zero])

def torus (a : A) : Perm (Option X) :=
  optionCongr ⟨C.stretch a,C.stretch a⁻¹,
    fun q => by rw [C.stretch_mul,inv_mul_cancel,C.stretch_one],
    fun q => by rw [C.stretch_mul,mul_inv_cancel,C.stretch_one]⟩

@[simp] theorem torus_top (a : A) : C.torus a none = none := rfl
@[simp] theorem torus_apply (a : A) (p : X) :
    C.torus a (some p) = some (C.stretch a p) := rfl

theorem torus_injective : Function.Injective C.torus := by
  intro a b e
  exact C.faithful (funext fun p => Option.some.inj (DFunLike.congr_fun e (some p)))

@[simp] theorem torus_one : C.torus 1 = 1 := by
  apply Equiv.ext
  rintro (_|p) <;> simp [C.stretch_one]

theorem torus_mul (a b : A) : C.torus a * C.torus b = C.torus (a*b) := by
  apply Equiv.ext
  rintro (_|p) <;> simp [C.stretch_mul]

theorem torus_inv (a : A) : (C.torus a)⁻¹ = C.torus a⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [torus_mul,mul_inv_cancel,torus_one])

theorem torus_move (a : A) (p : X) :
    C.torus a * C.root p = C.root (C.stretch a p) * C.torus a := by
  apply Equiv.ext
  rintro (_|q) <;> simp [C.stretch_shift]

def flipPoint : Option X → Option X
  | none => some 0
  | some p => if p = 0 then none else some (C.reverse p)

theorem flip_twice : Function.Involutive C.flipPoint := by
  rintro (_|p)
  · simp [flipPoint]
  by_cases h : p = 0
  · simp [flipPoint,h]
  simp [flipPoint,h,C.reverse_ne h,C.reverse_twice]

def flip : Perm (Option X) := ⟨C.flipPoint,C.flipPoint,C.flip_twice,C.flip_twice⟩

@[simp] theorem flip_top : C.flip none = some 0 := rfl
@[simp] theorem flip_zero : C.flip (some 0) = none := if_pos rfl

theorem flip_apply {p : X} (h : p ≠ 0) :
    C.flip (some p) = some (C.reverse p) := if_neg h

@[simp] theorem flip_inv : C.flip⁻¹ = C.flip := rfl
@[simp] theorem flip_mul : C.flip * C.flip = 1 := Equiv.ext C.flip_twice

theorem stretch_ne (a : A) {p : X} (n : p ≠ 0) : C.stretch a p ≠ 0 := by
  intro e
  apply n
  have h := congrArg (C.stretch a⁻¹) e
  rwa [C.stretch_mul,inv_mul_cancel,C.stretch_one,C.stretch_zero] at h

theorem flip_torus (a : A) : C.flip * C.torus a = C.torus a⁻¹ * C.flip := by
  apply Equiv.ext
  rintro (_|p)
  · simp [C.stretch_zero]
  by_cases n : p = 0
  · simp [n,C.stretch_zero]
  simp [C.flip_apply n,C.flip_apply (C.stretch_ne a n),C.reverse_stretch]

end Ovoid

end QIso.Supplement
