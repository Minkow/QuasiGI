import Mathlib.FieldTheory.Finite.Basic

/-!
# A square root of Frobenius in odd degree

On a field of order p^(2m+1), the (m+1)-fold Frobenius
squares to the p-th power map.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.RootAction
universe v
variable {F : Type v} [Field F] [Finite F] (p m : ℕ) [Fact p.Prime] [CharP F p]

def half : F ≃+* F :=
  RingEquiv.ofBijective (iterateFrobenius F p (m+1))
    (bijective_iterateFrobenius F p (m+1))

theorem half_sq (q : Nat.card F = p^(2*m+1)) (x : F) : half p m (half p m x) = x^p := by
  letI := Fintype.ofFinite F
  change iterateFrobenius F p (m+1) (iterateFrobenius F p (m+1) x) = _
  rw [iterateFrobenius_def,iterateFrobenius_def,←pow_mul,←pow_add,
    show m+1+(m+1) = 2*m+1+1 by omega,pow_succ,←q,Nat.card_eq_fintype_card,
    pow_mul,FiniteField.pow_card]

end QIso.Supplement.RootAction
