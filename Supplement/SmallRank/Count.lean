import Supplement.Threshold.Tests
import Supplement.Index.Least
import Quasigroup.ShortAnswer

/-!
# Bounding automorphisms by a short generating list

For the small constant range the first generator can be chosen of
order at least three. The minimum index improves the final step.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open Short Overlap

def Generated (T : Type v) [Group T] (k : ℕ) : Prop :=
  ∃ L : List T, L.length ≤ k ∧ groupOf L = ⊤

theorem Generated.bound [Finite T] {k : ℕ} (h : Generated T k) :
    Nat.card (MulAut T) ≤ Nat.card T ^ k := by
  obtain ⟨L,b,c⟩ := h
  let ev : MulAut T → Fin L.length → T := fun f i => f (L.get i)
  have inj : Function.Injective ev := by
    intro f g e
    have le : groupOf L ≤ f.toMonoidHom.eqLocus g.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      intro x m
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ L from m)
      exact congrFun e i
    rw [c] at le
    exact MulEquiv.ext (fun x => le (Subgroup.mem_top x))
  refine (Nat.card_le_card_of_injective ev inj).trans ?_
  rw [Nat.card_fun,Nat.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos b

variable [Finite T]

theorem grow (L : List T) (k : ℕ) :
    ∃ M : List T, M.length ≤ L.length+k ∧
      (groupOf M = ⊤ ∨ 2^k * Nat.card (groupOf L) ≤ Nat.card (groupOf M)) := by
  induction k with
  | zero => exact ⟨L,le_rfl,Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨M,m,h⟩ := ih
    by_cases t : groupOf M = ⊤
    · exact ⟨M,by omega,Or.inl t⟩
    obtain ⟨g,_,ng⟩ := Set.not_subset.mp (show ¬ (⊤ : Subgroup T) ≤ groupOf M from
      fun e => t (top_unique e))
    have b : groupOf M < groupOf (g::M) := by
      refine lt_of_le_not_ge (by rw [Short.extend]; exact le_sup_right) ?_
      exact fun u => ng (u (Subgroup.subset_closure (show g ∈ {x | x ∈ g::M} from List.mem_cons_self)))
    refine ⟨g::M,by rw [List.length_cons]; omega,Or.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (h.resolve_left t)).trans (doubles b)

theorem first (h : Diagonal.Nonabelian T) : ∃ a : T, 3 ≤ Nat.card (groupOf [a]) := by
  have r : ∃ a : T, a⁻¹ ≠ a := by
    by_contra! k
    obtain ⟨a,b,p⟩ := h
    exact p (by rw [←k (a*b),mul_inv_rev,k,k])
  obtain ⟨a,t⟩ := r
  have n : a ≠ 1 := fun e => t (by rw [e,inv_one])
  have u : orderOf a ≠ 1 := by rwa [Ne,orderOf_eq_one_iff]
  have v : orderOf a ≠ 2 := by
    intro e
    have k := pow_orderOf_eq_one a
    rw [e,sq] at k
    exact t (inv_eq_iff_mul_eq_one.mpr k)
  have k := orderOf_pos a
  have e : groupOf [a] = Subgroup.zpowers a := by
    rw [groupOf,Subgroup.zpowers_eq_closure]
    congr 1
    ext
    simp
  exact ⟨a,by rw [e,Nat.card_zpowers]; omega⟩

variable [IsSimpleGroup T]

theorem eleven (h : 2^40 < Nat.card T) : 11 ≤ leastIndex T := by
  obtain ⟨X,_,ρ,k,m⟩ := Index.least T
  have i : Function.Injective (fun a : T => (ρ a : X → X)) :=
    fun _ _ e => k (Equiv.ext (congrFun e))
  have d := Nat.card_le_card_of_injective _ i
  rw [Nat.card_fun,m] at d
  by_contra! p
  exact h.not_ge (d.trans (((Nat.pow_le_pow_left (show leastIndex T ≤ 10 by omega) _).trans
    (Nat.pow_le_pow_right (by decide) (show leastIndex T ≤ 10 by omega))).trans (by decide)))

omit [Finite T] [IsSimpleGroup T] in
theorem chain {m k n x : ℕ} (s : x ≤ 2^m) (a : m*k ≤ n) : x^k ≤ 2^n :=
  (Nat.pow_le_pow_left s k).trans ((pow_mul 2 m k).symm.le.trans
    (Nat.pow_le_pow_right (by decide) a))

theorem forty_two (na : Diagonal.Nonabelian T) (small : Nat.card T ≤ 2^42) :
    Nat.card (MulAut T) ≤ 2^1600 := by
  rcases le_or_gt (Nat.card T) (2^40) with p|p
  · obtain ⟨L,_,c,k⟩ := Short.subset (Set.univ : Set T)
    rw [Subgroup.closure_univ] at c k
    rw [Subgroup.card_top] at k
    have h : Generated T 40 :=
      ⟨L,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (k.trans p),c⟩
    exact h.bound.trans ((Nat.pow_le_pow_left p _).trans (by rw [←pow_mul]))
  obtain ⟨a,d⟩ := first na
  obtain ⟨L,k,c⟩ := grow [a] 37
  have h : Generated T 38 := by
    refine ⟨L,k,?_⟩
    by_contra u
    have l := (eleven p).trans (leastIndex_le u)
    have j := Nat.mul_le_mul ((Nat.mul_le_mul_left _ d).trans (c.resolve_left u)) l
    rw [(groupOf L).card_mul_index] at j
    exact (by decide : ¬ (2^37*3*11 ≤ 2^42)) (j.trans small)
  exact h.bound.trans (chain small (by decide : 42*38 ≤ 1600))

theorem small_test (na : Diagonal.Nonabelian T) (small : Nat.card T ≤ 2^42) :
    Threshold.Test T := by
  have b : 2^40 ≤ Threshold.height (1 : T) := le_max_left _ _
  exact ⟨1,(forty_two na small).trans (by
    rw [show (1600 : ℕ) = 40*40 from rfl,pow_mul]
    exact Nat.pow_le_pow_left b _)⟩

end QIso.Supplement.SmallRank
