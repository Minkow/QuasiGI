import Supplement.SimpleOrders.Automorphisms
import Supplement.SimpleOrders.Permutation
import Supplement.JointWeight.Tables

/-!
# Table actions under the coarser order bound

For the models with solvable outer group we have the original
replacement inequality. Every other group here is nonalternating
and can be kept whole. The larger coefficient fits the original
search bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open JointWeight
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem known_choice (na : Nonabelian T) (d : Direct T) :
    ∃ R : Replacement T, charge T ≤ 20 * ∑ _ : Fin R.count, lg (leastIndex R.B) := by
  haveI := d.soluble na
  obtain ⟨R⟩ := replacement_exists T na
  refine ⟨R,?_⟩
  rw [charge,xi_soluble,add_zero]
  have m : factorWeight T ≤ 4 * ∑ _ : Fin R.count, lg (leastIndex R.B) := R.cost
  linarith [factor_pos na]

theorem Residual.choices (a : Residual.{u}) : Choices.{u} 20 := by
  intro J _ _ _ na
  by_cases h : Direct J
  · exact known_choice na h
  have nonalt : ¬ ∃ l, Alternating J l := fun c => h (.inl c)
  have f : factorWeight J = lg (leastIndex J) := by
    rw [factorWeight,if_pos na,degreeCost,dif_neg nonalt]
    rfl
  have two : 2 ≤ lg (leastIndex J) := by
    have l := least_five na
    simpa using floor_bits (n := leastIndex J) (k := 2) (by omega)
  refine ⟨{
    count := 1, B := J, nonab := na
    embed := Pi.evalMonoidHom (fun _ : Fin 1 => J) 0, faithful := ?_, cost := ?_},?_⟩
  · intro x y e
    funext i
    rw [Subsingleton.elim i 0]
    exact e
  · simp only [sum_const,card_univ,Fintype.card_fin,one_smul]
    change factorWeight J ≤ 4 * lg (leastIndex J)
    linarith
  change charge J ≤ 20 * ∑ _ : Fin 1, lg (leastIndex J)
  rw [sum_const,card_univ,Fintype.card_fin,one_smul,charge,f]
  linarith [outer_cost a na h]

variable {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α] {c : ℝ}

theorem mass (p : PrimitivePrice.{u}) (j : PrimitiveLinear.{u} c)
    (h : Choices.{u} 20) (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 40*linearConstant c*Real.logb 2 (Fintype.card α) := by
  have b : 2 ≤ linearConstant c := by unfold linearConstant; linarith [le_max_right c 6]
  simpa only [show (2:ℝ)*20 = 40 by norm_num] using
    of_choices (by norm_num) h p.permutation (j.index_bound p).index b P ρ faithful acts

theorem Residual.table (a : Residual.{u}) (j : PrimitiveLinear.{u} c)
    (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ 40*linearConstant c*Real.logb 2 (Fintype.card α) :=
  mass a.local_bound.price j a.choices P ρ faithful acts

end QIso.Supplement.SimpleOrders
