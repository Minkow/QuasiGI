import Supplement.Lattice.Trace

/-!
# Estimating the number of paired directions by height

For any root x the sum of its inner products with all positive
roots is twice its height. This gives a lower bound from a single
tall root, without identifying the highest root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

namespace Form
variable (P : Form I)

variable [Fintype I]

theorem reflect_erase (o : P.Obtuse) (i : I) {M : Type*} [AddCommMonoid M]
    (f : Vector I → M) :
    ∑ y ∈ P.positiveRoots.erase (simple i), f (P.reflect i y) =
    ∑ y ∈ P.positiveRoots.erase (simple i), f y := by
  let S := P.positiveRoots.erase (simple i)
  have u : ∀ y ∈ S, P.reflect i y ∈ S := by
    intro y h
    obtain ⟨n,g⟩ := mem_erase.mp h
    have a := P.mem_positiveRoots.mp g
    refine mem_erase.mpr ⟨?_,P.mem_positiveRoots.mpr (a.reflected o n)⟩
    intro b
    have e := congrArg (P.reflect i) b
    rw [reflect_twice,reflect_self] at e
    exact (P.simple_pos i).exclusive (e ▸ a)
  have j := (P.reflect_injective i).injOn (s := (S : Set (Vector I)))
  exact sum_nbij _ u j (surjOn_of_injOn_of_card_le _ u j le_rfl) fun _ _ => rfl

theorem simple_sum (o : P.Obtuse) (i : I) :
    ∑ y ∈ P.positiveRoots, P.B (simple i) y = 2 := by
  have g := P.reflect_erase o i (P.B (simple i))
  simp only [reflect_pair,sum_neg_distrib] at g
  rw [←add_sum_erase _ _ (P.mem_positiveRoots.mpr (P.simple_pos i)),P.base]
  omega

theorem height_sum (o : P.Obtuse) (x : Vector I) :
    ∑ y ∈ P.positiveRoots, P.B x y = 2 * ht x := by
  simp_rw [P.left_expand x]
  rw [sum_comm,ht,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,P.simple_sum o,mul_comm]

theorem height_bound (o : P.Obtuse) {x : Vector I} (e : P.Root x) :
    2 * ht x ≤ (P.near x).card + (2:ℤ) := by
  let f : Vector I → ℤ := fun y => (if P.B x y = 1 then 1 else 0) + (if y = x then 2 else 0)
  have h : ∀ y ∈ P.positiveRoots, P.B x y ≤ f y := by
    intro y m
    by_cases a : y = x
    · subst y; norm_num [f,show P.B x x = 2 from e]
    have t := P.strict e (P.mem_positiveRoots.mp m).1 (Ne.symm a)
    dsimp only [f]; split_ifs <;> omega
  rw [←P.height_sum o]
  refine (sum_le_sum h).trans ?_
  have k : P.positiveRoots ⊆ P.roots := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg k (f := f) (fun y _ _ => ?_)).trans ?_
  · dsimp only [f]; split_ifs <;> omega
  dsimp only [f]
  rw [sum_add_distrib,←sum_filter,←sum_filter]
  have b : P.roots.filter (fun y => y = x) = {x} := by ext; simp; rintro rfl; exact e
  rw [b,sum_singleton]
  simp [near]

end Form

end QIso.Supplement.SimplyLaced
