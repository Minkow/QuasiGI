import Supplement.RootSimple.Span
import Supplement.RootTrace.Block
import Supplement.RootSimple.Outside

/-!
# Odd characteristic

A reflection with trivial image identifies two torus
elements whose weights on the other root are 1 and −1.
The opposite parameter can be chosen by subtracting its
negative because two is invertible.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {H : Type v} [Group H]
variable {P : Coordinates K F G} {π : G →* H}
namespace Apartment
variable (S : Apartment P)
include S

omit S [Algebra F K] in
theorem kill_sign {E : Type v} [Field E] {f : E → G} (p : SumLaw f) (n : (2:E) ≠ 0)
    (h : ∀ x, π (f x) = π (f (-x))) (t : E) : π (f t) = 1 := by
  let a := t/2
  have u : a+a = t := by rw [←two_mul]; exact mul_div_cancel₀ _ n
  have k : π (f a) * π (f a) = 1 :=
    calc
      _ = π (f a) * π (f (-a)) := congrArg (π (f a) * ·) (h a)
      _ = 1 := by rw [←map_mul,←p a (-a),add_neg_cancel,p.zero,map_one]
  rwa [←u,p a a,map_mul]

theorem neg_lift : P.lift (-1) = -1 :=
  Units.ext (by rw [S.included,Units.val_neg,Units.val_neg,Units.val_one,Units.val_one,map_neg,map_one])

theorem short_kills (odd : (2 : F) ≠ 0) (h : π P.short.s = 1) :
    ∀ x, π (P.B x) = 1 := by
  apply kill_sign P.long.plus odd
  intro y
  have r := P.first 1 (-1)
  rw [S.neg_lift,div_one] at r
  have j : π (P.t 1 (-1)) = π (P.t (-1) (-1)) := by
    rw [←r]
    exact (killed_conj h _).symm
  have e := congrArg (fun g => MulAut.conj g (π (P.B y))) j
  change MulAut.conj (π (P.t 1 (-1))) (π (P.long.X y)) =
    MulAut.conj (π (P.t (-1) (-1))) (π (P.long.X y)) at e
  rw [←apply_conj,←apply_conj,P.long_weight,P.long_weight,map_one,S.sign,neg_sq,one_pow,
    div_one,one_div,inv_neg,inv_one,Units.val_neg,Units.val_one,one_mul,neg_one_mul] at e
  exact e

theorem long_kills (odd : (2 : F) ≠ 0) (h : π P.long.s = 1) :
    ∀ x, π (P.A x) = 1 := by
  have k : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F K)).mpr odd
  apply kill_sign P.short.plus k
  intro x
  have r := P.second (-1) 1
  rw [S.sign,div_one] at r
  have j : π (P.t (-1) 1) = π (P.t (-1) (-1)) := by
    rw [←r]
    exact (killed_conj h _).symm
  have e := congrArg (fun g => MulAut.conj g (π (P.A x))) j
  change MulAut.conj (π (P.t (-1) 1)) (π (P.short.X x)) =
    MulAut.conj (π (P.t (-1) (-1))) (π (P.short.X x)) at e
  rw [←apply_conj,←apply_conj,P.short_weight,P.short_weight,map_one,S.neg_lift,neg_sq,one_pow,
    div_one,one_div,inv_neg,inv_one,Units.val_neg,Units.val_one,one_mul,neg_one_mul] at e
  exact e

theorem odd_kernel [Finite G] [Finite K] [Finite F] (odd : ¬ CharP F 2)
    (n : π.ker ≠ ⊥) : π.ker = ⊤ := by
  have m : (2:F) ≠ 0 := fun e =>
    odd ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using e))
  obtain ⟨_,C,i,R,o⟩ := S.placed
  obtain ⟨j,h⟩ := R.gallery.kill_turn odd n
  by_cases e : j = i
  · rw [e,←o.long] at h
    have r := S.long_kills m h
    exact S.span r (S.short_kills m (kill_reflection P.short r))
  have t : j = !i := by cases i <;> cases j <;> simp_all
  rw [t,←o.short] at h
  have r := S.short_kills m h
  exact S.span (S.long_kills m (kill_reflection P.long r)) r

end Apartment

end QIso.Supplement.Hexagon
