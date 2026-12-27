import Quasigroup.PermutationMass
import Supplement.TableWeight.Weight

/-!
# Permutation estimates in the primitive case

The external input is a weak form of Corollary 1.2 of Maróti
(2002). It is a hypothesis only for degree at least five and
excludes every action containing the alternating group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Overlap Subgroup Diagonal Primitive Equiv MulAction
universe u

def PrimitiveThree := ∀ (α : Type u) [Fintype α] [DecidableEq α]
    (J : Subgroup (Perm α)), 5 ≤ Fintype.card α → IsPreprimitive J α →
    ¬ alternatingGroup α ≤ J → Nat.card J ≤ 3^Fintype.card α

private theorem factorial_four {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ 4) :
    m.factorial ≤ 4^(m-1) := by
  induction m, lo using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [Nat.factorial_succ, show m + 1 - 1 = m - 1 + 1 by omega, pow_succ']
    exact Nat.mul_le_mul hi (ih (by omega))

private theorem three_four {m : ℕ} (h : 5 ≤ m) : 3^m ≤ 4^(m-1) := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ, show m + 1 - 1 = m - 1 + 1 by omega, pow_succ]
    exact Nat.mul_le_mul ih (by decide)

private theorem cube_four {m : ℕ} (h : 5 ≤ m) : m^3 * 2 ≤ 4^(m-1) := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    have r := Nat.pow_le_pow_left (show 2*(m+1) ≤ 3*m by omega) 3
    rw [mul_pow,mul_pow] at r
    rw [show m + 1 - 1 = m - 1 + 1 by omega,pow_succ 4]
    omega

theorem log_cost {m : ℕ} (h : 5 ≤ m) :
    3 * lg m + 1 ≤ 2 * ((m:ℝ)-1) := by
  have hp : 0 < m := by omega
  have p := monotone (by positivity) (cube_four h)
  rw [lg_mul (by positivity) (by decide),lg_pow,lg_pow,
    show lg 4 = 2 by rw [show 4 = 2^2 by decide,lg_pow]; norm_num [lg],
    show lg 2 = 1 by simp [lg],Nat.cast_sub (by omega : 1 ≤ m)] at p
  push_cast at p
  linarith

variable {α : Type u} [Fintype α] [DecidableEq α] (J : Subgroup (Perm α))

theorem contains (h : 5 ≤ Fintype.card α) (le : alternatingGroup α ≤ J) :
    weight.plusCyclic.total J ≤ 3 * lg (Fintype.card α) + 1 := by
  letI := alt_simple h
  have na := alt_nonab h
  have alt : Alternating (alternatingGroup α) (Fintype.card α) :=
    ⟨h,⟨(Fintype.equivFin α).altCongrHom⟩⟩
  let f := Perm.sign.comp J.subtype
  let e : f.ker ≃* alternatingGroup α := subgroupOfEquivOfLe le
  have ker : weight.plusCyclic.total f.ker ≤ 3 * lg (Fintype.card α) := by
    rw [weight.plusCyclic.congr e,Weight.account,xi_simple na,sub_self,add_zero,simple na]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (monotone (leastIndex_pos (alternatingGroup α)) (alt_index alt)) (by norm_num))
  have bound : Nat.card (J ⧸ f.ker) ≤ 2 :=
    (Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective f)).trans
      (by rw [Nat.card_eq_fintype_card,Fintype.card_units_int])
  have tail := monotone (Nat.card_pos (α := J ⧸ f.ker)) bound
  rw [show lg 2 = 1 by simp [lg]] at tail
  have eq := weight.plusCyclic.extension (QuotientGroup.mk' f.ker)
    (QuotientGroup.mk'_surjective f.ker)
  rw [QuotientGroup.ker_mk'] at eq
  rw [eq]
  exact add_le_add ker ((plus_bits _).trans tail)

def EitherWeight (w : Weight.{u}) := w = permWeight ∨ w = weight.plusCyclic

theorem EitherWeight.positive {w : Weight.{u}} (use : EitherWeight w) : w.Positive := by
  rcases use with rfl|rfl
  · exact Weight.plus_positive omega_positive
  exact Weight.plus_positive TableWeight.positive

theorem EitherWeight.bits {w : Weight.{u}} (use : EitherWeight w) (G : Type u) [Group G]
    [Finite G] : w.total G ≤ Factors.bits G := by
  rcases use with rfl|rfl
  · exact perm_bits G
  exact plus_bits G

omit [DecidableEq α] in
theorem primitive {w : Weight.{u}} (use : EitherWeight w) (order : PrimitiveThree.{u})
    [Nontrivial J] (prim : IsPreprimitive J α) :
    w.total J ≤ 2*((Fintype.card α : ℝ)-1) := by
  have low : 1 < Fintype.card α := by
    by_contra! h
    haveI : Subsingleton α := ⟨Fintype.card_le_one_iff.mp h⟩
    exact (not_subsingleton J) inferInstance
  by_cases alt : 5 ≤ Fintype.card α ∧ alternatingGroup α ≤ J
  · rcases use with rfl|rfl
    · have hm : (5:ℝ) ≤ Fintype.card α := by exact_mod_cast alt.1
      linarith [contains_alt J alt.1 alt.2]
    exact (contains J alt.1 alt.2).trans (log_cost alt.1)
  have h : Nat.card J ≤ 4^(Fintype.card α-1) := by
    by_cases large : 5 ≤ Fintype.card α
    · exact (order _ J large prim (fun le => alt ⟨large,le⟩)).trans (three_four large)
    have d := J.card_le_card_group
    rw [Nat.card_perm,Nat.card_eq_fintype_card (α := α)] at d
    exact d.trans (factorial_four low.le (by omega))
  have a := (use.bits J).trans (bits_of_four h)
  rwa [Nat.cast_sub low.le,Nat.cast_one] at a

end QIso.Supplement.TableWeight
