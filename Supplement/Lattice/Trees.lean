import Supplement.Lattice.Size

/-!
# Sums over connected sets of simple roots

Positive definiteness prevents an extra edge from spoiling a
connected extension. It suffices to exhibit one edge crossing the
cut at each step.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

def total (S : Finset I) : Vector I := ∑ i ∈ S, simple i

theorem total_coord (S : Finset I) (i : I) : total S i = if i ∈ S then 1 else 0 := by
  simp [total,sum_apply,simple]

theorem total_nonneg (S : Finset I) : 0 ≤ total S := fun i => by
  rw [total_coord,Pi.zero_apply]; split <;> norm_num

theorem ht_total [Fintype I] (S : Finset I) : ht (total S) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [ht,total]
  | @insert i s h ih =>
    have e : total (insert i s) = simple i + total s := sum_insert h
    rw [e,ht_add,ht_simple,ih,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_comm]

namespace Form
variable (P : Form I)

def Edge (i j : I) : Prop := P.B (simple i) (simple j) = -1

def Joined (S : Finset I) (a : I) : Prop :=
  a ∈ S ∧ ∀ T ⊆ S, a ∈ T →
    (∀ i ∈ T, ∀ j ∈ S, P.Edge i j → j ∈ T) → T = S

theorem edge_symm {i j : I} (h : P.Edge i j) : P.Edge j i :=
  (P.symm _ _).trans h

theorem edge_ne {i j : I} (h : P.Edge i j) : i ≠ j := by
  rintro rfl
  rw [Edge,P.base] at h
  omega

theorem total_pair (i : I) (S : Finset I) :
    P.B (simple i) (total S) = ∑ j ∈ S, P.B (simple i) (simple j) := map_sum _ _ _

theorem extend (o : P.Obtuse) {i j : I} {S : Finset I} (e : P.Root (total S))
    (m : i ∈ S) (n : j ∉ S) (b : P.Edge i j) : P.Root (total (insert j S)) := by
  have h : P.B (simple j) (total S) ≤ -1 := by
    rw [total_pair,←add_sum_erase _ _ m,show P.B (simple j) (simple i) = -1 from P.edge_symm b]
    exact add_le_of_nonpos_right (sum_nonpos fun k hk => o _ _
      (fun f => n (f ▸ mem_of_mem_erase hk)))
  have g : simple j ≠ -total S := by
    intro f
    have t := congrFun f j
    rw [simple_self,Pi.neg_apply,total_coord,if_neg n,neg_zero] at t
    exact one_ne_zero t
  have k := P.strict (P.root j) (P.neg e) g
  rw [map_neg] at k
  rw [show total (insert j S) = simple j + total S from sum_insert n]
  exact P.add_root (P.root j) e (by omega)

theorem joined_root (o : P.Obtuse) {S : Finset I} {a : I} (c : P.Joined S a) :
    P.Root (total S) := by
  let U := S.powerset.filter fun T => a ∈ T ∧ P.Root (total T)
  have t : {a} ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr c.1),
    mem_singleton_self _,by simpa [total] using P.root a⟩
  obtain ⟨T,m,k⟩ := exists_max_image U Finset.card ⟨_,t⟩
  obtain ⟨b,d,e⟩ := mem_filter.mp m
  have h := mem_powerset.mp b
  refine (c.2 T h d ?_) ▸ e
  intro i hi j hj g
  by_contra n
  have r : insert j T ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj h),
    mem_insert_of_mem d,P.extend o e hi n g⟩
  have l := k _ r
  rw [card_insert_of_notMem n] at l
  omega
end Form

end QIso.Supplement.SimplyLaced
