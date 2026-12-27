import Supplement.IndexArithmetic

/-!
# Charging successive centralizers

The measure is the dimension of the algebra spanned by the remaining
subgroup. A small factor of algebra dimension a costs at most q^(3a/2)
and divides the available dimension by at least a. A large factor is
handled separately, with the centralizer bounded in the original group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup Moving
universe v
variable {q d : ℕ} {P : Type v} [Group P]

def Cheap (P : Type v) [Group P] (M : ℕ) :=
  ∃ R : Subgroup P, R.Normal ∧ Quasi R ∧ R.index ≤ M^5

def Progress (H : Subgroup P) (q d : ℕ) (size : Subgroup P → ℕ) : Prop :=
  ∀ K : Subgroup P, K.Normal → K ≤ H → q < Nat.card K →
    ∃ (D : Subgroup P) (a : ℕ), D.Normal ∧ D ≤ H ∧ 2 ≤ a ∧ a ≤ d ∧
      a * size D ≤ size K ∧ Nat.card K ^ 2 ≤ q^(3*a) * Nat.card D ^ 2

variable {H : Subgroup P} {size : Subgroup P → ℕ}

theorem chain (positive : ∀ K ≤ H, 0 < size K)
    (step : Progress H q d size) (K : Subgroup P) (n : K.Normal) (sub : K ≤ H) :
    ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a ≤ d) ∧ l.prod ≤ size K ∧
      Nat.card K ^ 2 ≤ q^(3*l.sum+2) := by
  generalize eq : size K = b
  induction b using Nat.strong_induction_on generalizing K with
  | h b ih =>
    by_cases z : Nat.card K ≤ q
    · refine ⟨[],by simp,?_,by simpa using Nat.pow_le_pow_left z 2⟩
      simpa [←eq] using (positive K sub)
    obtain ⟨D,a,t,u,lo,hi,e,f⟩ := step K n sub (lt_of_not_ge z)
    obtain ⟨l,ok,p,g⟩ := ih (size D) (by nlinarith [positive D u]) D t u rfl
    refine ⟨a::l,?_,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro (And.intro lo hi) ok
    · rw [List.prod_cons,←eq]
      exact (Nat.mul_le_mul_left _ p).trans e
    rw [List.sum_cons,mul_add,add_assoc,pow_add]
    exact f.trans (Nat.mul_le_mul_left _ g)

theorem large_step_required (hq : 2 ≤ q) (hd : 4 ≤ d)
    (normal : H.Normal) (index : H.index ≤ q) (cap : size H ≤ d^2)
    (positive : ∀ K ≤ H, 0 < size K) (step : Progress H q d size)
    (big : (q^d)^4 < Nat.card P) : False := by
  obtain ⟨l,ok,p,e⟩ := chain positive step H normal le_rfl
  have b := total hd ok (p.trans cap)
  have c := Nat.mul_le_mul (Nat.pow_le_pow_left index 2) e
  rw [←mul_pow,index_mul_card,←pow_add] at c
  have w := Nat.pow_lt_pow_left big (by decide : 2 ≠ 0)
  rw [←pow_mul,←pow_mul] at w
  exact w.not_ge (c.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem discard (index : H.index ≤ q)
    (big : (q^d)^4 < Nat.card P) {D : Subgroup P} (small : q * Nat.card D ≤ q^d)
    (cost : Nat.card H ≤ q^(3*d) * Nat.card D) : False := by
  have e := Nat.mul_le_mul index cost
  rw [index_mul_card,mul_left_comm] at e
  exact big.not_ge (e.trans ((Nat.mul_le_mul_left _ small).trans_eq
    (by rw [←pow_add,←pow_mul,show 3*d+d = d*4 by omega])))

end QIso.Supplement.Index
