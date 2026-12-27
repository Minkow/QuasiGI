import Supplement.Ree.Word

/-!
# Reversal and translations suffice for the Ree model

A square root of -1 would be carried to itself or its negative by
the twist, so would be fixed by cubing. Hence the sign word gives
the other coset of the squares in the cyclic multiplicative group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

include S in
theorem no_root {x : K} (e : x^2 = -1) : False := by
  have k : (S.σ x)^2 = x^2 := by rw [←map_pow,e,map_neg,map_one]
  have f : S.σ (S.σ x) = x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with b|b
    · rw [b,b]
    rw [b,map_neg,b,neg_neg]
  rw [S.twice,pow_succ,e,neg_one_mul] at f
  have z := self_neg f.symm
  rw [z,zero_pow (by decide)] at e
  exact neg_ne_zero.mpr one_ne_zero e.symm

theorem torus_pow (t : Kˣ) (n : ℕ) : S.chart.torus (t^n) = S.chart.torus t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,←S.chart.torus_mul,ih]

variable [Finite K]

theorem short_eq : S.chart.short = group S := by
  obtain ⟨t,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  obtain ⟨n,e⟩ := (Submonoid.mem_powers_iff (-1) t).mp (gen (-1))
  have d : S.chart.torus t ∈ S.chart.short := by
    rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
    · rw [pow_add,←sq] at e
      exact (no_root S (x := ↑(t^m)) (by simpa using congrArg Units.val e)).elim
    rw [two_mul,pow_succ,pow_add,←sq] at e
    have h := sign_short S
    rw [←e,←S.chart.torus_mul] at h
    simpa using S.chart.short.mul_mem
      (S.chart.short.inv_mem (S.chart.squares (pair S) (t^m))) h
  apply S.chart.short_eq
  intro a
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff a t).mp (gen a)
  rw [torus_pow]
  exact S.chart.short.pow_mem d m

def present : S.chart.short ≃* group S :=
  MulEquiv.subgroupCongr (short_eq S)

end QIso.Supplement.Ree
