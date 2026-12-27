import Supplement.SimpleOrders.Previous

/-!
# The least degree of a faithful transitive action

The two published statements use action terminology. For a
finite simple group, the least degree of a faithful transitive
action is the least proper subgroup index. Every action realizing
this minimum is primitive. We do not choose a canonical action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.StandardSocles
open Overlap Factors Subgroup MulAction
universe u v

def degrees (T : Type u) [Group T] : Set ℕ :=
  {n | ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (_ : MulAction T X),
    IsPretransitive T X ∧ Function.Injective (toPermHom T X) ∧ Nat.card X = n}

variable {T : Type u} [Group T] [Finite T] [Nontrivial T]
  {X : Type v} [Finite X] [MulAction T X] [IsPretransitive T X]

omit [Finite T] [Finite X] [IsPretransitive T X] in
theorem faithful_nontrivial (i : Function.Injective (toPermHom T X)) :
    Nontrivial X := by
  by_contra! s
  obtain ⟨g,h⟩ := exists_ne (1 : T)
  exact h (i (Equiv.ext (fun _ => Subsingleton.elim _ _)))

omit [Finite T] [Nontrivial T] in
theorem proper [Nontrivial X] (x : X) : stabilizer T x ≠ ⊤ := by
  intro h
  have v := index_stabilizer_of_transitive T x
  rw [h,index_top] at v
  exact (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial X)).ne v

theorem primitive [Nontrivial X] (d : Nat.card X = leastIndex T) : IsPreprimitive T X := by
  let x := Classical.arbitrary X
  apply (isCoatom_stabilizer_iff_preprimitive T x).mp
  refine ⟨proper x,fun B lt => ?_⟩
  by_contra ne
  have m := index_strictAnti lt
  rw [index_stabilizer_of_transitive,d] at m
  exact m.not_ge (leastIndex_le ne)

theorem least (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] :
    IsLeast (degrees G) (leastIndex G) := by
  constructor
  · obtain ⟨B,n,d⟩ := attained G
    refine ⟨G ⧸ B,inferInstance,inferInstance,inferInstance,inferInstance,?_,
      B.index_eq_card.symm.trans d⟩
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [←normalCore_eq_ker]
    exact (inferInstance : B.normalCore.Normal).eq_bot_or_eq_top.resolve_right
      (fun e => n (top_unique (e.ge.trans B.normalCore_le)))
  rintro n ⟨Y,_,_,_,tr,i,rfl⟩
  haveI := faithful_nontrivial i
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (leastIndex_le (proper (T := G) y)).trans_eq (index_stabilizer_of_transitive G y)

end QIso.Supplement.StandardSocles
