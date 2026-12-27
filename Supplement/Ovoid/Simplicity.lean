import Supplement.Ovoid.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A simplicity test using one regular square and one word

Conjugation by a fixed-point-free diagonal gives a bijective
commutator map on the finite root group. Once the translations
vanish, it suffices to express reversal modulo these translations
by a square of a diagonal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Perm Subgroup
universe v
variable {X A : Type v} [Zero X] [CommGroup A]

namespace Ovoid
variable (C : Ovoid X A)
variable {Y : Type v} [Group Y] (π : C.group →* Y)

def RegularSquare : Prop :=
  ∃ b : A, ∀ x, C.stretch (b^2) x = x → x = 0

theorem commutators {a : A} (free : ∀ x, C.stretch a x = x → x = 0) :
    Function.Injective (fun x => C.shift (C.stretch a x) (C.opposite x)) := by
  intro x y e
  have h : C.U (C.stretch a x) * (C.U x)⁻¹ = C.U (C.stretch a y) * (C.U y)⁻¹ := by
    rw [C.U_inv,C.U_inv,C.U_mul,C.U_mul]
    exact congrArg _ e
  let z := C.shift (C.opposite y) x
  have m : C.U z = (C.U y)⁻¹ * C.U x := by rw [U_inv,U_mul]
  have j : C.stretch a z = z := by
    apply C.U_injective
    rw [←C.D_move,m,←MulAut.conj_apply,map_mul,map_inv,MulAut.conj_apply,MulAut.conj_apply,
      C.D_move,C.D_move]
    exact inv_mul_eq_iff_eq_mul.mpr (by rw [←mul_assoc,←h,inv_mul_cancel_right])
  rw [free z j,C.U_zero] at m
  exact C.U_injective (inv_mul_eq_one.mp m.symm).symm

theorem kill_roots [Finite X] (f : C.RegularSquare) (d : ∀ b, π (C.D (b^2)) = 1)
    (x : X) : π (C.U x) = 1 := by
  obtain ⟨b,r⟩ := f
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (C.commutators r) x
  rw [←C.U_mul,←C.D_move,←C.U_inv]
  simp [d]

theorem short_all (s : C.short = C.group) (u : ∀ p, π (C.U p) = 1)
    (w : π C.W = 1) : π.ker = ⊤ := by
  have e : C.short ≤ π.ker.map C.group.subtype := by
    apply (closure_le _).mpr
    rintro g (⟨p,rfl⟩|m)
    · exact mem_map_of_mem _ (MonoidHom.mem_ker.mpr (u p))
    · rw [show g = C.flip from m]
      exact mem_map_of_mem _ (MonoidHom.mem_ker.mpr w)
  rw [s] at e
  apply top_unique
  intro g _
  obtain ⟨z,k,m⟩ := e g.property
  exact (Subtype.ext m : z = g) ▸ k

def Word : Prop :=
  ∃ p q r : X, ∃ a : A, C.W * C.U q * C.W * C.U p * C.W = C.U r * C.D (a^2)

theorem kill_flip (e : C.Word) (u : ∀ p, π (C.U p) = 1)
    (d : ∀ b, π (C.D (b^2)) = 1) : π C.W = 1 := by
  obtain ⟨p,q,r,a,h⟩ := e
  have t : C.W * C.W = 1 := Subtype.ext C.flip_mul
  have b : π C.W * π C.W = 1 := by rw [←map_mul,t,map_one]
  simpa only [map_mul,u,d,mul_one,b,one_mul] using congrArg π h

theorem simple [Finite X] (k : C.Pair) {p : ℕ} [Fact p.Prime]
    (o : RootAction.Orders X A p) (s : C.short = C.group)
    (f : C.RegularSquare) (e : C.Word) : IsSimpleGroup C.group := by
  letI : Nontrivial C.group := ⟨C.W,1,fun h =>
    Option.some_ne_none (0 : X) (congrArg (fun g : C.group => g.val none) h)⟩
  constructor
  intro H n
  by_cases b : H = ⊥
  · exact Or.inl b
  right
  let ρ := QuotientGroup.mk' H
  have t : ρ.ker = H := QuotientGroup.ker_mk' H
  have d := C.kill_squares ρ k (by rwa [t]) o
  have u := C.kill_roots ρ f d
  exact t.symm.trans (C.short_all ρ s u (C.kill_flip ρ e u d))

theorem affine_word (k : C.Pair) {p q : X} (n : p ≠ 0) (e : q = C.opposite (C.reverse p)) :
    ∃ r a, C.W * C.U q * C.W * C.U p * C.W = C.U r * C.D a := by
  have b : (C.action k).act (C.W * C.U q * C.W * C.U p * C.W) none = none := by
    change (C.flip * C.root q * C.flip * C.root p * C.flip) none = none
    simp [C.flip_apply n,C.shift_zero,e,C.opposite_shift]
  obtain ⟨r,a,t⟩ := (C.action k).affine b
  exact ⟨r,a,t.symm⟩

theorem square_word [Nontrivial X] (k : C.Pair) (h : ∀ a : A, ∃ b, b^2 = a) : C.Word := by
  obtain ⟨p,n⟩ := exists_ne (0 : X)
  obtain ⟨r,a,t⟩ := C.affine_word k n rfl
  obtain ⟨b,rfl⟩ := h a
  exact ⟨p,_,r,b,t⟩

theorem noncommuting [Nontrivial X] (e : Y ≃* C.group) :
    ∃ a b : Y, a*b ≠ b*a := by
  obtain ⟨x,n⟩ := exists_ne (0 : X)
  refine ⟨e.symm (C.U x),e.symm C.W,fun h => n ?_⟩
  have r : C.U x * C.W = C.W * C.U x := by simpa using congrArg e h
  have t := congrArg Subtype.val r
  change C.root x * C.flip = C.flip * C.root x at t
  simpa [C.shift_zero] using congrArg (fun g : Perm (Option X) => g none) t

end Ovoid

end QIso.Supplement
