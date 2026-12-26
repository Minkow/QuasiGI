import Supplement.Unital.Double

/-!
# Restricting a pair stabilizer to a cyclic diagonal

Evaluation at one generator bounds the index of the pointwise
stabilizer. The same calculation puts every commutator in it.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement.Unital
open Subgroup MulAction Factors
universe u v w
variable {T : Type v} [Group T] {p : ℕ} {P Q : Sylow p T}

def fixers (P Q : Sylow p T) : Subgroup (both P Q) where
  carrier := {a | ∀ x ∈ diagonal P Q, a.val x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b h k x m
    change a.val (b.val x) = x
    rw [k x m,h x m]
  inv_mem' := by
    intro a h x m
    apply a.val.injective
    change a.val (a.val⁻¹ x) = _
    rw [MulAut.apply_inv_self,h x m]

theorem acts_by_power [IsCyclic (diagonal P Q)] (a : both P Q) :
    ∃ n : ℤ, ∀ x ∈ diagonal P Q, a.val x = x^n := by
  obtain ⟨g,h⟩ := IsCyclic.exists_generator (α := diagonal P Q)
  obtain ⟨n,e⟩ := h ⟨a.val g.val,preserves a g.property⟩
  have y : g.val ^ n = a.val g.val := congrArg (fun u : diagonal P Q => u.val) e
  refine ⟨n,fun x m => ?_⟩
  obtain ⟨i,l⟩ := h ⟨x,m⟩
  have j : g.val ^ i = x := congrArg (fun u : diagonal P Q => u.val) l
  rw [←j,map_zpow,←y,←zpow_mul,←zpow_mul,mul_comm]

theorem derived_fix [IsCyclic (diagonal P Q)] :
    derivedSeries (both P Q) 1 ≤ fixers P Q := by
  rw [derivedSeries_succ]
  apply commutator_le.mpr
  intro a _ b _
  obtain ⟨i,r⟩ := acts_by_power a
  obtain ⟨j,s⟩ := acts_by_power b
  intro x m
  let g := (b*a)⁻¹
  have n := preserves g m
  have k : (a*b).val (g.val x) = (b*a).val (g.val x) := by
    change a.val (b.val _) = b.val (a.val _)
    rw [r _ (preserves b n),s _ (preserves a n),r _ n,s _ n,←zpow_mul,←zpow_mul,mul_comm]
  rw [Outer.ratio]
  change (a*b).val (g.val x) = x
  rw [k]
  exact MulAut.apply_inv_self _ _ _

theorem count_fix [Finite T] [IsCyclic (diagonal P Q)] :
    Nat.card (both P Q) ≤ Nat.card (diagonal P Q) * Nat.card (fixers P Q) := by
  obtain ⟨g,h⟩ := IsCyclic.exists_generator (α := diagonal P Q)
  let f (a : both P Q) : diagonal P Q := ⟨_,preserves a g.property⟩
  apply Index.label_count _ id Function.injective_id f
  intro a b k x m
  have z : a.val g.val = b.val g.val := congrArg Subtype.val k
  obtain ⟨i,l⟩ := h ⟨x,m⟩
  have j : g.val ^ i = x := congrArg (fun u : diagonal P Q => u.val) l
  change b.val⁻¹ (a.val x) = x
  apply b.val.injective
  rw [MulAut.apply_inv_self,←j,map_zpow,map_zpow,z]

theorem solvable_pair [IsCyclic (diagonal P Q)]
    (h : ∀ a b : fixers P Q, a*b = b*a) : IsSolvable (both P Q) := by
  refine ⟨2,eq_bot_iff.mpr ?_⟩
  rw [derivedSeries_succ]
  apply commutator_le.mpr
  intro a m b n
  exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg (fun z : fixers P Q => z.val) (h ⟨_,derived_fix m⟩ ⟨_,derived_fix n⟩)))

end QIso.Supplement.Unital
