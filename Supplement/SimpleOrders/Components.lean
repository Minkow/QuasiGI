import Supplement.SimpleOrders.Bound

/-!
# Local inequalities for the permutation estimate and the square-root conversion
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

/-- The stabilizer need not be fixed by any outer automorphism. -/
theorem Bound.local_bound (v : Bound T) (na : Nonabelian T)
    (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J)
    (miss : ¬ (inside h).range ≤ B) : bits J ≤ 16 * lg B.index := by
  letI := Fintype.ofFinite (J ⧸ B)
  have d : leastIndex T ≤ B.index := by
    rw [B.index_eq_card,Nat.card_eq_fintype_card]
    exact leastIndex_action ((MulAction.toPermHom J (J ⧸ B)).comp (inside h))
      ((coset_faithful h miss).comp (inside_injective h na))
  have b := monotone Nat.card_pos (J.card_le_card_group.trans
    (v.trans (Nat.pow_le_pow_left d _)))
  rw [lg_pow] at b
  norm_num at b
  exact b

def Local : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J)
      (B : Subgroup J), ¬ (inside h).range ≤ B →
        ComponentCost B.index (bits J) ∨ bits J ≤ 16 * lg B.index

theorem Residual.local_bound (a : Residual.{u}) : Local.{u} := by
  intro U _ _ _ na other J h B miss
  by_cases c : ExplicitModel U
  · exact Or.inl (c.local_bound na other J h B miss)
  by_cases s : Supported U
  · left
    rw [B.index_eq_card]
    exact s.1.component na J h _ (coset_faithful h miss)
  exact Or.inr ((a U na other c s).local_bound na J h B miss)

/-- The quadratic estimate is used with multiplicity, once per
nonabelian simple composition factor. -/
def LogSquare : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    bits T ≤ 25 * (factorWeight T)^2

theorem Local.simple (a : Local.{u}) : LogSquare.{u} := by
  intro U _ _ _ na
  by_cases alt : ∃ l, Alternating U l
  · obtain ⟨l,h⟩ := alt
    rw [factor_alt na h]
    nlinarith [alt_log h,sq_nonneg (l:ℝ)]
  have eq : factorWeight U = lg (leastIndex U) := by
    rw [factorWeight,if_pos na,degreeCost,dif_neg alt]
    rfl
  have lo : 1 ≤ lg (leastIndex U) := eq ▸ factor_pos na
  rw [eq]
  by_cases tiny : leastIndex U ≤ 24
  · have le : (leastIndex U : ℝ) ≤ 24 := by exact_mod_cast tiny
    have hb : bits U ≤ (leastIndex U:ℝ)*lg (leastIndex U) := factorial_log (simple_perm_bound U)
    nlinarith [mul_le_mul_of_nonneg_right le (zero_le_one.trans lo)]
  obtain ⟨J,h,B,_,miss,n,e⟩ := Bases.inner_action na
  have b := a U na (fun i v => alt ⟨i,v⟩) J h B miss
  rw [e,show bits J = bits U from by unfold bits; rw [n]] at b
  rcases b with s|s
  · have g := s.1 (by omega)
    unfold budget at g
    nlinarith only [lo,g]
  nlinarith only [lo,s]

end QIso.Supplement.SimpleOrders
