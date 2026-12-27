import Supplement.SimpleOrders.Models

/-!
# Recovering the new input from the earlier ones

Only the coset action of the inner group at its own least index
is used for the power estimate. The argument makes no extension
of that action to the full automorphism group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open JointWeight
variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

/-- Small orders require no separate information. -/
theorem eighth (a : 2^26 < Nat.card T → Nat.card T ≤ leastIndex T ^ 7) :
    Nat.card T ≤ leastIndex T ^ 8 := by
  by_cases m : 2^26 < Nat.card T
  · exact (a m).trans (Nat.pow_le_pow_right (leastIndex_pos T) (by decide))
  by_cases t : 10 ≤ leastIndex T
  · exact (le_of_not_gt m).trans ((by decide : 2^26 ≤ (10:ℕ)^8).trans
      (Nat.pow_le_pow_left t 8))
  have pos := leastIndex_pos T
  have b : ∀ n : ℕ, 0 < n → n.factorial ≤ n^(n-1) := by
    intro n nh
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases j : n = 0
      · subst n; decide
      rw [Nat.factorial_succ,Nat.succ_sub_one]
      have k := (ih (by omega)).trans (Nat.pow_le_pow_left (Nat.le_succ n) (n-1))
      exact (Nat.mul_le_mul_left (n+1) k).trans_eq (by
        rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)])
  exact (simple_perm_bound _).trans ((b _ pos).trans (Nat.pow_le_pow_right pos (by omega)))

omit [Finite T] in
/-- It suffices to supply one small base for the simple group in
one action of minimum degree, and an independent bound on its
automorphism group. No action of the outer group is needed. -/
theorem of_one_action {X : Type*} [Finite X] [Nonempty X] [MulAction T X]
    (d : Nat.card X = leastIndex T) (b : Bases.HasBase T X 8)
    (a : Nat.card (MulAut T) ≤ Nat.card T^2) : Bound T := by
  have h := a.trans (Nat.pow_le_pow_left b.order 2)
  rwa [←pow_mul,d] at h

theorem of_short_base {X : Type*} [Finite X] [Nonempty X] [MulAction T X]
    (d : Nat.card X = leastIndex T) (b : Bases.HasBase T X 7)
    (o : Nat.card (Out T) ≤ leastIndex T) :
    Nat.card (MulAut T) ≤ leastIndex T^8 := by
  have h := (Nat.card_le_card_of_surjective _
    (MulAut.conj : T →* MulAut T).rangeRestrict_surjective).trans b.order
  rw [d] at h
  rw [←(inners T).index_mul_card,index_eq_card,pow_succ']
  exact Nat.mul_le_mul o h

/-- An application of a base theorem may restrict both the acting group
and the degree. In particular, the stabilizer is not required to be
invariant under any outer automorphism. -/
def Seven : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ MatrixSource T →
      ∀ (X : Type u) [Finite X] [Nontrivial X] [MulAction T X],
        Nat.card X = leastIndex T → MulAction.IsPreprimitive T X →
        Function.Injective (MulAction.toPermHom T X) → Bases.HasBase T X 7

/-- Use only the coset action of T. Maximality gives primitivity
and the core is trivial by simplicity. -/
theorem Seven.power (b : Seven.{u}) (o : OuterOrder.{u}) (na : Nonabelian T)
    (a : ∀ l, ¬ Factors.Alternating T l) (c : ¬ ClassicalFrom 0 T) :
    Nat.card (MulAut T) ≤ leastIndex T ^ 8 := by
  obtain ⟨B,m,d⟩ := Bases.minimal (G := T)
  rw [B.index_eq_card] at d
  haveI : Nontrivial (T ⧸ B) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [d]; exact leastIndex_two T)
  have p : MulAction.IsPreprimitive T (T ⧸ B) := by
    apply (MulAction.isCoatom_stabilizer_iff_preprimitive T (QuotientGroup.mk (1 : T))).mp
    rwa [MulAction.stabilizer_quotient]
  have i : Function.Injective (MulAction.toPermHom T (T ⧸ B)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [←normalCore_eq_ker]
    exact (inferInstance : B.normalCore.Normal).eq_bot_or_eq_top.resolve_right
      (fun e => m.1 (top_unique (e.ge.trans B.normalCore_le)))
  exact of_short_base d (b T na a (fun h => c ((matrix_iff na).mp h)) _ d p i) (o T na)

theorem Seven.nonclassical (b : Seven.{u}) (o : OuterOrder.{u}) : Nonclassical.{u} :=
  fun U _ _ _ na a c => (b.power o na a c).trans (Nat.pow_le_pow_right (leastIndex_pos U)
    (by decide : 8 ≤ 16))

theorem of_minimum (na : Nonabelian T) (b : Bases.OnCosets T)
    (a : Nat.card (MulAut T) ≤ Nat.card T^2) : Bound T := by
  have k := a.trans (Nat.pow_le_pow_left (eighth (b.minimum na)) 2)
  rwa [←pow_mul] at k

theorem of_pair (na : Nonabelian T) (b : Bases.OnCosets T)
    (p : ∃ x y : T, closure {x,y} = ⊤) : Bound T :=
  of_minimum na b (Index.aut_pair p)

theorem residual_of_previous (b : RemainingBases.{u}) (o : RemainingOuter.{u}) :
    Residual.{u} := by
  intro J _ _ _ na other c uns
  have p : ¬ Fusion.Power J (Nat.card (MulAut J)) := by
    intro f
    have d : Direct J ∨ Nat.card (Out J) ≤ leastIndex J :=
      or_iff_not_imp_left.mpr (o J na)
    exact uns ⟨f,d⟩
  exact of_minimum na (b J na other c p) (o.square J na)

end QIso.Supplement.SimpleOrders
