import Supplement.Rotation.Signs

/-!
# A separable block in characteristic three

Over the prime field of order three, the two nonzero traces in
the companion family have repeated roots. Instead multiply the
two opposite unit shears. Its square changes the two signs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}

variable (h : (3 : K) = 0)

def ternary (K : Type v) [Field K] (e : i ≠ j) :=
  move K e.symm 1 * move K e 1

theorem ternary_left (e : i ≠ j) (v : N → K) :
    (ternary K e • v) i = v i + v j := by
  rw [ternary,MulAction.mul_smul,outside _ _ _ e,pivot,one_mul]

theorem ternary_off (e : i ≠ j) (v : N → K) (a : k ≠ i) (b : k ≠ j) :
    (ternary K e • v) k = v k := by
  rw [ternary,MulAction.mul_smul,outside _ _ _ b,outside _ _ _ a]

include h
theorem ternary_right (e : i ≠ j) (v : N → K) :
    (ternary K e • v) j = v i - v j := by
  rw [ternary,MulAction.mul_smul,pivot,outside _ _ _ e.symm,pivot]
  linear_combination v j * h

theorem ternary_sq (e : i ≠ j) : (ternary K e)^2 = signs K e := by
  apply Special.columns
  intro l
  funext r
  rw [sq,MulAction.mul_smul,entry]
  by_cases a : r = i
  · subst r
    rw [if_pos (Or.inl rfl),ternary_left,ternary_left,ternary_right h]
    linear_combination (Special.axis K l i) * h
  by_cases b : r = j
  · subst r
    rw [if_pos (Or.inr rfl),ternary_right h,ternary_left,ternary_right h]
    linear_combination (Special.axis K l j) * h
  rw [ternary_off _ _ a b,ternary_off _ _ a b,if_neg (not_or.mpr ⟨a,b⟩),one_mul]

theorem ternary_recover [Fintype K] (e : i ≠ j) :
    (ternary K e) ^ (Fintype.card K ^ 2) = ternary K e := by
  have odd : Odd (Fintype.card K) := by
    rcases Nat.even_or_odd (Fintype.card K) with ev|o
    · have z := (ev.neg_one_pow (α := K)).symm.trans (FiniteField.pow_card (-1 : K))
      have c : (1 : K) = 0 := by linear_combination h - z
      exact (one_ne_zero c).elim
    exact o
  have four : (ternary K e)^4 = 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,ternary_sq h]
    apply Special.columns
    intro l
    funext r
    rw [sq,MulAction.mul_smul,entry,entry,one_smul]
    split <;> simp
  obtain ⟨d,t⟩ := odd
  rw [t,show (2*d+1)^2 = 4*(d^2+d)+1 by ring,pow_succ,pow_mul,four,one_pow,one_mul]

end QIso.Supplement.Rotation
