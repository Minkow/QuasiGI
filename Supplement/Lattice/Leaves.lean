import Supplement.Lattice.Degree
import Supplement.Diagram.Action

/-!
# Positive definiteness controls the diagram

Every induced subgraph admits a leaf. For a connected diagram,
twice the sum of all simple roots minus the sum of the leaves
has positive norm. This leaves room for at most three leaves.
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

open Diagram
variable [Fintype I]

theorem peel_graph (o : P.Obtuse) : Peels P.Edge := by
  intro T n
  let S := T.toFinset
  have m : ∀ i, i ∈ S ↔ i ∈ T := fun i => Set.mem_toFinset
  have z : total S ≠ 0 := by
    obtain ⟨i,h⟩ := n
    intro e
    have g := congrFun e i
    rw [total_coord,if_pos ((m _).mpr h),Pi.zero_apply] at g
    exact one_ne_zero g
  have b : ∃ i ∈ S, 0 < P.B (simple i) (total S) := by
    by_contra! t
    have p := P.positive _ z
    rw [P.total_left] at p
    exact p.not_ge (sum_nonpos t)
  obtain ⟨i,e,b⟩ := b
  rw [P.degree o e] at b
  have c := Finset.card_le_one.mp (show (P.neighbors S i).card ≤ 1 by omega)
  exact ⟨i,(m i).mp e,fun j a k h f g => c j (P.mem_neighbors.mpr ⟨(m j).mpr a,f⟩)
    k (P.mem_neighbors.mpr ⟨(m k).mpr h,g⟩)⟩

theorem leaf_weight (o : P.Obtuse) {i : I} (h : Leaf P.Edge i) :
    1 ≤ P.B (simple i) (total univ) := by
  have e : (P.neighbors univ i).card ≤ 1 := Finset.card_le_one.mpr fun j a k b =>
    h j k (P.mem_neighbors.mp a).2 (P.mem_neighbors.mp b).2
  rw [P.degree o (mem_univ i)]
  omega

theorem few (o : P.Obtuse) {a : I} (c : P.Joined univ a) :
    Nat.card (Leaves P.Edge) ≤ 3 := by
  let L := univ.filter (Leaf P.Edge)
  let w := total (univ : Finset I)
  let z := total L
  have b : (L.card:ℤ) ≤ P.B z w := by
    rw [P.total_left]
    have g := sum_le_sum (s := L) (fun i h => P.leaf_weight o (mem_filter.mp h).2)
    rwa [sum_const,nsmul_eq_mul,mul_one] at g
  have g : P.B w w = 2 := P.joined_root o c
  have f : P.B z z ≤ 2*(L.card:ℤ) := P.norm_upper o L
  have d : w+w-z ≠ 0 := by
    intro e
    have k := congrFun e a
    dsimp only [w,z] at k
    rw [Pi.sub_apply,Pi.add_apply,total_coord,total_coord,if_pos (mem_univ _),
      Pi.zero_apply] at k
    split at k <;> omega
  have h := P.positive _ d
  simp only [map_sub,map_add,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,P.symm w z] at h
  have t : Nat.card (Leaves P.Edge) = L.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  omega

theorem small (o : P.Obtuse) {a : I} (c : P.Joined univ a) : Small P.Edge :=
  ⟨fun _ _ => P.edge_symm,P.peel_graph o,(P.few o c).trans (by decide)⟩

end Form

end QIso.Supplement.SimplyLaced
