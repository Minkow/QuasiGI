import Supplement.JointWeight.Bounds

/-!
# Small outer contributions vanish

A proper centralizer of order at least two and the elementary
five-point bound suffice. The exact least degree for alternating
groups follows from the size of the symmetric group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem least_five (na : Nonabelian T) : 5 ≤ leastIndex T := by
  obtain ⟨U,h,e⟩ := attained T
  exact (index_five na U h).trans_eq e

theorem simple_ten (na : Nonabelian T) : 10 ≤ Nat.card T := by
  obtain ⟨x,y,h⟩ := na
  let P := centralizer ({x} : Set T)
  have ne : P ≠ ⊤ := fun e => h (Eq.symm (mem_centralizer_singleton_iff.mp
    (show y ∈ P by rw [e]; exact mem_top _)))
  haveI : Nontrivial P := by
    have hx : x ∈ P := mem_centralizer_singleton_iff.mpr rfl
    refine ⟨⟨⟨x,hx⟩,1,fun e => h ?_⟩⟩
    rw [show x = 1 from congrArg Subtype.val e,one_mul,mul_one]
  exact (Nat.mul_le_mul (index_five ⟨x,y,h⟩ P ne)
    (show 2 ≤ Nat.card P from Finite.one_lt_card)).trans_eq P.index_mul_card

/-- Any nonzero contribution contains at least one nonabelian
simple factor. No classification of groups of small order is needed. -/
theorem gap (G : Type u) [Group G] [fin : Finite G] : xi G = 0 ∨ lg 10 ≤ xi G := by
  have m := omegaWeight.series G
  generalize omegaWeight.total G = a at m
  revert fin
  induction m with
  | nil =>
    intro _
    exact .inl (xi_abelian (fun _ _ => Subsingleton.elim _ _))
  | @step G T _ _ _ _ q onto _ ih =>
    intro fin
    letI := Finite.of_surjective _ onto
    rw [xi_extension q onto]
    by_cases na : Nonabelian T
    · right
      rw [xi_simple na]
      exact (monotone (by decide) (simple_ten na)).trans
        (le_add_of_nonneg_left (xi_nonneg _))
    have comm : ∀ x y : T, x*y = y*x := fun x y => by_contra fun h => na ⟨x,y,h⟩
    rw [xi_abelian comm,add_zero]
    exact ih

theorem small_outer (h : OuterMass.{u}) (na : Nonabelian T) (small : leastIndex T < 10) :
    xi (Out T) = 0 := by
  have less : lg (leastIndex T) < lg 10 := Real.logb_lt_logb (by norm_num)
    (Nat.cast_pos.mpr (leastIndex_pos T)) (Nat.cast_lt.mpr small)
  exact (gap (Out T)).resolve_right (not_le.mpr ((h T na).trans_lt less))

theorem alternating_degree {l : ℕ} (a : Alternating T l) : leastIndex T = l := by
  refine le_antisymm (alt_index a) ?_
  by_contra! h
  obtain ⟨k,⟨e⟩⟩ := a
  have f := (simple_perm_bound T).trans (Nat.factorial_le (show leastIndex T ≤ l-1 by omega))
  have d := alt_order k
  rw [←Nat.card_congr e.toEquiv] at d
  have y : l.factorial = l * (l-1).factorial := by
    cases l with
    | zero => omega
    | succ m => exact Nat.factorial_succ m
  have lge : 2 * (l-1).factorial < l * (l-1).factorial :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  omega

end QIso.Supplement.JointWeight
