import Quasigroup.AbelianCost
import Supplement.Primitive.Estimates

/-!
# An auxiliary composition weight with a cap on large factors

Keep the logarithm of the full order up to three times the logarithm
of the least index. The cap is used for missing coordinates and for
primitive linear actions. Multiplicities are retained throughout.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Overlap Subgroup Diagonal Primitive Finset
universe u
variable {G : Type u} [Group G]

def value (T : Type u) [Group T] [Nontrivial T] :=
  min (bits T) (3 * lg (leastIndex T))

def weight : Weight.{u} where
  value T _ _ := if Nonabelian T then value T else 0
  iso := by
    intro G H _ _ _ _ e
    simp only [comm_iso e, value, bits, Nat.card_congr e.toEquiv, leastIndex_iso e]

theorem value_nonneg (T : Type u) [Group T] [Nontrivial T] [Finite T] :
    0 ≤ value T := by
  have h : 0 ≤ lg (leastIndex T) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast leastIndex_pos T)
  exact le_min (bits_nonneg _) (by positivity)

theorem simple [Finite G] [IsSimpleGroup G] (na : Nonabelian G) :
    weight.total G = value G := by
  rw [(weight.series G).simple]
  exact if_pos na

theorem compare_mass [fin : Finite G] :
    0 ≤ weight.total G ∧ weight.total G ≤ xi G ∧ weight.total G ≤ 3 * indexMass G := by
  have h := weight.series G
  generalize weight.total G = x at h ⊢
  revert fin
  induction h with
  | nil =>
    intro _
    exact ⟨le_rfl,xi_nonneg _,mul_nonneg (by norm_num) index_compare.1⟩
  | @step G T _ _ _ x q onto _ ih =>
    intro _
    letI := Finite.of_surjective _ onto
    have ev : indexMass G = indexMass q.ker + indexMass T := indexWeight.extension q onto
    rw [ev,mul_add,xi_extension q onto]
    have cost : 0 ≤ weight.value T ∧ weight.value T ≤ xi T ∧
        weight.value T ≤ 3 * indexMass T := by
      by_cases na : Nonabelian T
      · rw [show weight.value T = value T from if_pos na, xi_simple na, index_simple na]
        exact ⟨value_nonneg T,min_le_left _ _,min_le_right _ _⟩
      rw [show weight.value T = 0 from if_neg na]
      exact ⟨le_rfl,xi_nonneg _,mul_nonneg (by norm_num) index_compare.1⟩
    exact ⟨add_nonneg ih.1 cost.1,add_le_add ih.2.1 cost.2.1,add_le_add ih.2.2 cost.2.2⟩

theorem positive : weight.{u}.Positive := fun _ _ _ => compare_mass.1

theorem mass_bits [Finite G] : weight.total G ≤ bits G :=
  compare_mass.2.1.trans (xi_le_bits G)

theorem plus_bits (G : Type u) [Group G] [Finite G] : weight.plusCyclic.total G ≤ bits G := by
  rw [Weight.account]
  linarith [show weight.total G ≤ xi G from compare_mass.2.1]

theorem soluble (G : Type u) [Group G] [Finite G] [IsSolvable G] : weight.total G = 0 :=
  le_antisymm (compare_mass.2.1.trans (xi_soluble G).le) (positive _)

variable {I : Type u} {T : I → Type u} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)]

theorem joint [Finite G] (nonab : ∀ i, Nonabelian (T i)) {S : Finset I}
    {f : ∀ i, G →* T i} (j : Joint S f) : ∑ i ∈ S, value (T i) ≤ weight.total G := by
  induction S using Finset.induction_on generalizing G with
  | empty => simpa using positive G
  | @insert i S hi ih =>
    have onto := j.onto (mem_insert_self _ _)
    have h : Joint S (Overlap.restrict f (f i).ker) :=
      j.normal_slice nonab (subset_insert _ _) (by
        intro k hk le
        have h₀ := j.separated (mem_insert_of_mem hk) (mem_insert_self i S)
          (show i ≠ k by rintro rfl; exact hi hk)
        exact bot_ne_top (((Subgroup.map_eq_bot_iff _).mpr le).symm.trans h₀))
    rw [weight.extension _ onto,simple (nonab i),sum_insert hi,add_comm]
    exact add_le_add (ih h) le_rfl

end QIso.Supplement.TableWeight
