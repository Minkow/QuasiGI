import Supplement.Lattice.Leaves

/-!
# A tall root from a fork

Give weight two to every vertex, raise the branch vertex to
three and lower two leaves at distance at least two to one.
The resulting vector has squared length at most two, hence two.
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

structure Branch (a s d : I) : Prop where
  connected : P.Joined univ a
  degree : 3 ≤ (P.neighbors univ a).card
  left : Leaf P.Edge s
  right : Leaf P.Edge d
  apart : s ≠ d
  first : P.B (simple a) (simple s) = 0
  last : P.B (simple a) (simple d) = 0

theorem tall (o : P.Obtuse) {a s d : I} (e : P.Branch a s d) :
    ∃ x, P.Root x ∧ ht x = 2 * (Nat.card I : ℤ) - 1 := by
  let w := total (univ : Finset I)
  let x := w+w+simple a-simple s-simple d
  have c : P.B w w = 2 := P.joined_root o e.connected
  have l : 1 ≤ P.B (simple s) w := P.leaf_weight o e.left
  have r : 1 ≤ P.B (simple d) w := P.leaf_weight o e.right
  have j : P.B (simple a) w ≤ -1 := by
    rw [P.degree o (mem_univ a)]
    have := e.degree
    omega
  have g : P.B (simple s) (simple d) ≤ 0 := o _ _ e.apart
  have h : ht x = 2 * (Nat.card I : ℤ) - 1 := by
    rw [ht_sub,ht_sub,ht_add,ht_add,ht_total,card_univ,←Nat.card_eq_fintype_card,
      ht_simple,ht_simple,ht_simple]
    ring
  have k : x ≠ 0 := by
    intro f
    rw [f,show ht (0 : Vector I) = 0 by simp [ht]] at h
    omega
  have b : P.B x x ≤ 2 := by
    dsimp only [x]
    simp only [map_sub,map_add,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
      P.symm w (simple a),P.symm w (simple s),P.symm w (simple d),
      P.symm (simple d) (simple s),P.symm (simple d) (simple a),
      P.symm (simple s) (simple a),P.base,e.first,e.last,c]
    omega
  exact ⟨x,le_antisymm b (P.minimum k),h⟩

theorem select (o : P.Obtuse) {a s d : I} (e : P.Branch a s d) :
    ∃ i, (∀ j, (P.near (simple j)).card ≤ (P.near (simple i)).card) ∧
      4 * Nat.card I ≤ (P.near (simple i)).card + 4 ∧
      4 * P.positiveRoots.card ≤ Nat.card I * ((P.near (simple i)).card + 4) := by
  obtain ⟨i,_,m⟩ := exists_max_image univ (fun i => (P.near (simple i)).card)
    ⟨a,mem_univ a⟩
  have u := fun j => m j (mem_univ j)
  refine ⟨i,u,?_,P.trace_bound o u⟩
  obtain ⟨x,r,h⟩ := P.tall o e
  obtain ⟨l,j,rfl⟩ := r.orbit o
  have k := P.height_bound o r
  rw [P.near_word,h] at k
  have t := u j
  omega

end Form

end QIso.Supplement.SimplyLaced
