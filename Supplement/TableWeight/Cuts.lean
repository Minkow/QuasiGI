import Supplement.TableWeight.Weight

/-!
# Missing coordinates with both projection orders

If a cut projects onto a full factor, the opposite cut projects
normally into that factor. A missing coordinate then has a trivial
opposite projection. Otherwise both cuts pay a proper-subgroup
index. No normality is assumed for the original subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Finset Subgroup Diagonal Overlap Primitive Factors
universe u v
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    (H : Subgroup (∀ i, T i))

theorem full_cut {i : I} {S : Finset I} (top : projection H S i = ⊤)
    (U : Finset I) : (projection H U i).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ t
  obtain ⟨g,hg,rfl⟩ := (show t ∈ projection H S i from top.symm ▸ mem_top t)
  refine ⟨g * x * g⁻¹,⟨H.mul_mem (H.mul_mem hg.1 hx.1) (H.inv_mem hg.1),?_⟩,rfl⟩
  intro j hj
  simp [hx.2 j hj]

variable [∀ i, Finite (T i)] [Fintype I]

theorem cut_sum (f : ∀ i, Subgroup (T i))
    (h : (∏ i, (f i).index) = H.index) :
    ∑ i, lg (f i).index = lg H.index := by
  unfold lg
  rw [← h,Nat.cast_prod,Real.logb_prod _ _ (fun i _ =>
    Nat.cast_ne_zero.mpr (f i).index_ne_zero_of_finite)]

variable [∀ i, IsSimpleGroup (T i)] [LinearOrder I]

theorem cut_value (i : I) (nonab : Nonabelian (T i)) (miss : ¬Contained H i) :
    2 * value (T i) ≤ 3 * (lg (left H i).index + lg (right H i).index) := by
  have all : value (T i) ≤ lg (Nat.card (T i)) := min_le_left _ _
  have pos : 0 ≤ value (T i) := value_nonneg _
  by_cases a : left H i = ⊤
  · have b : right H i = ⊥ := (full_cut H a _).eq_bot_or_eq_top.resolve_right
      (fun b => miss (full_both H i nonab a b))
    rw [a,b,index_top,index_bot,show lg 1 = 0 by simp [lg]]
    linarith
  by_cases b : right H i = ⊤
  · have z : left H i = ⊥ := (full_cut H b _).eq_bot_or_eq_top.resolve_right
      (fun a => miss (full_both H i nonab a b))
    rw [z,b,index_bot,index_top,show lg 1 = 0 by simp [lg]]
    linarith
  have cap : value (T i) ≤ 3 * lg (leastIndex (T i)) := min_le_right _ _
  linarith [monotone (leastIndex_pos _) (leastIndex_le a),
    monotone (leastIndex_pos _) (leastIndex_le b)]

theorem missing_cost (nonab : ∀ i, Nonabelian (T i)) (D : Finset I) :
    ∑ i ∈ D.filter (fun i => ¬ Contained H i), value (T i) ≤ 3 * lg H.index := by
  let S := D.filter (fun i => ¬ Contained H i)
  have price : 2 * ∑ i ∈ S, value (T i) ≤
      3 * ∑ i, (lg (left H i).index + lg (right H i).index) := by
    rw [mul_sum,mul_sum]
    refine (sum_le_sum (s := S) (fun i h => cut_value H i (nonab i)
      (mem_filter.mp h).2)).trans ?_
    apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
    intro i _ _
    have free (L : Subgroup (T i)) : 0 ≤ lg L.index :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
    exact mul_nonneg (by norm_num) (add_nonneg (free _) (free _))
  rw [sum_add_distrib,cut_sum H _ (left_cost H),cut_sum H _ (right_cost H)] at price
  linarith only [price]

end QIso.Supplement.TableWeight
