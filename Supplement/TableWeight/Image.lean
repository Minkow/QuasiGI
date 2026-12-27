import Supplement.TableWeight.Permutation
import Supplement.TableWeight.Letters
import Supplement.TableWeight.InnerImage

/-!
# Charge each local conjugation image through its outer quotient

In a group between the inner and full automorphism groups the inner
part contributes a single simple factor. Its quotient is a subgroup
of the outer group. For weights that ignore
cyclic factors we need only the nonabelian part of the outer group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Overlap Diagonal Subgroup Primitive JointWeight
universe u
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] {w : Weight.{u}}

theorem double_log {d : ℕ} (large : 7 ≤ d) : 2 * lg d ≤ d - (1:ℝ) := by
  have b : d^2 ≤ 2^(d-1) := by
    induction d, large using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [show d + 1 - 1 = d - 1 + 1 by omega, pow_succ 2]
      nlinarith
  have dp : 0 < d := by omega
  have h := monotone (by positivity) b
  rw [lg_pow,lg_pow,show lg 2 = 1 by simp [lg],Nat.cast_sub (by omega : 1 ≤ d)] at h
  push_cast at h
  linarith

theorem simple_cost (use : EitherWeight w) (na : Nonabelian T) {d : ℕ}
    (large : 7 ≤ d) (degree : leastIndex T ≤ d) :
    w.total T + lg (leastIndex T) ≤ 2*((d:ℝ)-1) := by
  have low := monotone (leastIndex_pos T) degree
  have hi := double_log large
  have dh : (7:ℝ) ≤ d := by exact_mod_cast large
  rcases use with rfl|rfl
  · rw [permWeight,Weight.account,xi_simple na,sub_self,add_zero,
      show omegaWeight.total T = _ from omega_simple]
    by_cases alt : ∃ l, Alternating T l
    · obtain ⟨l,h⟩ := alt
      rw [factor_alt na h,←JointWeight.alternating_degree h]
      linarith [show (leastIndex T:ℝ) ≤ d by exact_mod_cast degree]
    have eq : factorWeight T = lg (leastIndex T) := by
      rw [factorWeight,if_pos na,degreeCost,dif_neg alt]
      rfl
    rw [eq]
    linarith
  rw [Weight.account,xi_simple na,sub_self,add_zero,simple na]
  linarith [show value T ≤ 3*lg (leastIndex T) from min_le_right _ _]

/-- One local estimate suffices for the primitive step. -/
structure PriceData (w : Weight.{u}) : Prop where
  positive : w.Positive
  bits : ∀ (G : Type u) [Group G] [Finite G], w.total G ≤ Factors.bits G
  local_cost : ∀ {U : Type u} [Group U] [Finite U] [IsSimpleGroup U], Nonabelian U →
    ∀ J : Subgroup (MulAut U), ContainsInner J →
      w.total J ≤ 2*((max 7 (leastIndex U) : ℕ) - (1:ℝ))

theorem full_price (use : EitherWeight w) (out : OuterOrder.{u}) : PriceData w := by
  refine ⟨use.positive,use.bits,?_⟩
  intro U _ _ _ na J inner
  obtain ⟨A,e⟩ := inner_image w na J inner
  have o : w.total A ≤ lg (leastIndex U) := (use.bits _).trans
    (monotone Nat.card_pos (A.card_le_card_group.trans (out U na)))
  rw [e]
  exact (add_le_add le_rfl o).trans (simple_cost use na (le_max_left _ _) (le_max_right _ _))

theorem bare_price (use : w = omegaWeight ∨ w = weight) (out : OuterMass.{u}) :
    PriceData w := by
  have bound (G : Type u) [Group G] [Finite G] : w.total G ≤ xi G := by
    rcases use with rfl|rfl
    · exact omega_le_xi _
    exact compare_mass.2.1
  have proof : EitherWeight w.plusCyclic := by
    rcases use with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  refine ⟨?_,fun G _ _ => (bound G).trans (xi_le_bits _),?_⟩
  · rcases use with rfl|rfl
    · exact omega_positive
    exact positive
  intro U _ _ _ na J inner
  obtain ⟨A,e⟩ := inner_image w na J inner
  have o := (bound A).trans ((xi_subgroup A).trans (out U na))
  rw [e]
  exact (add_le_add w.le_plusCyclic o).trans
    (simple_cost proof na (le_max_left _ _) (le_max_right _ _))

end QIso.Supplement.TableWeight
