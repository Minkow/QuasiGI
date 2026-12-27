import Supplement.Lattice.Trees

/-!
# The pairing with a sum of simple roots

Off the diagonal the only possible entries are zero and minus
one. The diagonal pairing within a set of vertices is two minus
the induced degree.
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

theorem entries (o : P.Obtuse) {i j : I} (n : i ≠ j) :
    P.Edge i j ∨ P.B (simple i) (simple j) = 0 := by
  have c : simple i ≠ -simple j := by
    intro f
    have h := congrFun f i
    rw [simple_self,Pi.neg_apply,simple_other n,neg_zero] at h
    exact one_ne_zero h
  have h := P.strict (P.root i) (P.neg (P.root j)) c
  rw [map_neg] at h
  have := o i j n
  unfold Edge
  omega

def neighbors (S : Finset I) (i : I) := S.filter (P.Edge i)

@[simp] theorem mem_neighbors {S : Finset I} {i j : I} :
    j ∈ P.neighbors S i ↔ j ∈ S ∧ P.Edge i j := mem_filter

theorem degree (o : P.Obtuse) {S : Finset I} {i : I} (m : i ∈ S) :
    P.B (simple i) (total S) = 2 - ((P.neighbors S i).card : ℤ) := by
  rw [total_pair]
  have g : ∀ j ∈ S, P.B (simple i) (simple j) =
      (if j = i then (2:ℤ) else 0) - (if P.Edge i j then 1 else 0) := by
    intro j _
    by_cases d : j = i
    · subst j
      rw [P.base,if_pos rfl,if_neg (fun e => P.edge_ne e rfl),sub_zero]
    rw [if_neg d]
    rcases P.entries o (Ne.symm d) with e|e
    · rw [if_pos e,zero_sub]
      exact e
    have q : ¬P.Edge i j := by rw [Edge,e]; decide
    rw [if_neg q,e,sub_zero]
  rw [sum_congr rfl g,sum_sub_distrib,←sum_filter,←sum_filter]
  have k : S.filter (fun j => j = i) = {i} := by ext; simp; rintro rfl; exact m
  rw [k,sum_singleton]
  simp [neighbors]

theorem total_left (S : Finset I) (y : Vector I) :
    P.B (total S) y = ∑ i ∈ S, P.B (simple i) y := by
  rw [P.symm,total,map_sum]
  exact sum_congr rfl fun _ _ => P.symm _ _

theorem norm_upper (o : P.Obtuse) (S : Finset I) :
    P.B (total S) (total S) ≤ 2 * (S.card:ℤ) := by
  rw [total_left]
  have h := sum_le_sum (s := S) (fun i e =>
    (P.degree o e).le.trans (sub_le_self _ (Int.natCast_nonneg _)))
  rwa [sum_const,nsmul_eq_mul,mul_comm] at h

end Form

end QIso.Supplement.SimplyLaced
