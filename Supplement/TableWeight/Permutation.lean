import Supplement.TableWeight.Primitive

/-!
# Orbit and block induction for a nonnegative composition weight

Cyclic factors may be included or omitted. The loss of
two per nonempty block pays for the group acting on the blocks.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Equiv Overlap Finset
universe u
variable {α β : Type u} [Fintype α] [Fintype β] {J : Subgroup (Perm α)} {w : Weight.{u}}

theorem partition_price (hp : w.Positive) (P : Blocks J.subtype β)
    (small : ∀ b, w.total (P.part b).range ≤ 2*((Fintype.card ↥(P.Fibre b) : ℝ)-1))
    (quot : w.total P.act.range ≤ 2*((Fintype.card β : ℝ)-1)) :
    w.total J ≤ 2*((Fintype.card α : ℝ)-1) := by
  have detect (g : P.K) (h : ∀ b ∈ univ, P.part b g = 1) : g = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro a
    exact (P.part_kernel _ g).mp (MonoidHom.mem_ker.mpr (h (P.q a) (mem_univ _))) a rfl
  have bound := (Weight.subdirect hp univ P.part detect).trans
    (sum_le_sum (fun b _ => small b))
  rw [← mul_sum,sum_sub_distrib,fibre_sum P,sum_const,card_univ,nsmul_eq_mul,mul_one] at bound
  rw [w.image P.act]
  exact (add_le_add bound quot).trans (le_of_eq (by ring))

def Smaller (w : Weight.{u}) (m : ℕ) := ∀ (β : Type u) [Fintype β] [Nonempty β]
    (K : Subgroup (Perm β)), Fintype.card β < m →
      w.total K ≤ 2*((Fintype.card β : ℝ)-1)

def Priced (w : Weight.{u}) := ∀ {α : Type u} [Fintype α] [Nonempty α]
    (J : Subgroup (Perm α)), w.total J ≤ 2*((Fintype.card α : ℝ)-1)

def Costs := ∀ {w : Weight.{u}}, EitherWeight w → Priced w

/-- The same induction also works with a solubility restriction.
Use True to require it and False to allow all finite groups. -/
theorem close_if (requireSoluble : Prop) (hp : w.Positive) (step :
    ∀ (α : Type u) [Fintype α] [Nonempty α] (J : Subgroup (Perm α)) [Nontrivial J],
      (requireSoluble → IsSolvable J) → MulAction.IsPreprimitive J α →
      (∀ (β : Type u) [Fintype β] [Nonempty β] (K : Subgroup (Perm β)),
        (requireSoluble → IsSolvable K) → Fintype.card β < Fintype.card α →
        w.total K ≤ 2*((Fintype.card β : ℝ)-1)) →
      w.total J ≤ 2*((Fintype.card α : ℝ)-1)) :
    ∀ {α : Type u} [Fintype α] [Nonempty α] (J : Subgroup (Perm α)),
      (requireSoluble → IsSolvable J) → w.total J ≤ 2*((Fintype.card α : ℝ)-1) := by
  intro α _ _ J sol
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h m ih =>
    rcases subsingleton_or_nontrivial J with t|t
    · rw [(w.series J).trivial]
      have hp : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by rw [← h]; exact Fintype.card_pos)
      linarith
    by_cases prim : MulAction.IsPreprimitive J α
    · rw [← h]
      apply step α J sol prim
      intro β _ _ K sk small
      exact ih _ (small.trans_eq h) K sk rfl
    obtain ⟨B,f,P,many,less⟩ := partition_of_nonprimitive prim
    haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp many
    rw [← h]
    apply partition_price hp P
    · intro b
      haveI := P.one_fibre b
      refine ih _ ((fibre_smaller P many b).trans_eq h) _ ?_ rfl
      intro r
      haveI := sol r
      exact solvable_of_surjective (P.part b).rangeRestrict_surjective
    · refine ih _ (less.trans_eq h) _ ?_ rfl
      intro r
      haveI := sol r
      exact solvable_of_surjective P.act.rangeRestrict_surjective

theorem close (hp : w.Positive) (step :
    ∀ (α : Type u) [Fintype α] [Nonempty α] (J : Subgroup (Perm α)) [Nontrivial J],
      MulAction.IsPreprimitive J α → Smaller w (Fintype.card α) →
      w.total J ≤ 2*((Fintype.card α : ℝ)-1)) : Priced w := by
  intro α _ _ J
  refine close_if False hp ?_ J False.elim
  intro β _ _ K _ _ p ih
  exact step β K p (fun γ _ _ L => ih γ L False.elim)

theorem PrimitiveThree.costs (order : PrimitiveThree.{u}) : Costs.{u} := by
  intro w use
  apply close use.positive
  intro α _ _ J _ prim _
  exact primitive J use order prim

theorem Costs.omega (order : Costs.{u}) : Priced omegaWeight.{u} :=
  fun {_} _ _ J => omegaWeight.le_plusCyclic.trans (order (.inl rfl) J)

theorem Costs.lambda (order : Costs.{u}) : Priced weight.{u} :=
  fun {_} _ _ J => weight.le_plusCyclic.trans (order (.inr rfl) J)

theorem permutation (order : Priced omegaWeight.{u}) :
    PermutationBound.{u} 2 := by
  intro I f H
  rcases isEmpty_or_nonempty I with t|t
  · haveI : Subsingleton H := inferInstance
    rw [omega_soluble]
    positivity
  · exact (order H).trans (by linarith)

end QIso.Supplement.TableWeight
