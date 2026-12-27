import Supplement.Lattice.Count

/-!
# Counting the root system by simple coordinates

For each simple root, symmetrize the summand by its reflection.
Summing the resulting diagonal entries over the basis gives a
trace identity without an irreducibility hypothesis.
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

variable [Fintype I]

theorem coordinate_sum (i : I) :
    ∑ y ∈ P.roots, y i * P.B (simple i) y = (P.near (simple i)).card + (4:ℤ) := by
  let f : Vector I → ℤ := fun y => y i * P.B (simple i) y
  have u : ∀ y ∈ P.roots, P.B (simple i) y * P.B (simple i) y =
      f y + f (P.word [i] y) := by
    intro y _
    dsimp only [f]
    rw [word_cons,word_nil,reflect_pair,reflect_def,Pi.sub_apply,Pi.smul_apply,
      zsmul_eq_mul,Int.cast_id,simple_self]
    ring
  have h := sum_congr (s₂ := P.roots) rfl u
  rw [P.moment (P.root i),sum_add_distrib,P.permute [i] f] at h
  change ∑ y ∈ P.roots, f y = _
  omega

theorem trace (o : P.Obtuse) :
    ∑ i, ((P.near (simple i)).card + 4) = 4 * P.positiveRoots.card := by
  have e : ∑ i, ((P.near (simple i)).card + (4:ℤ)) = 2 * (P.roots.card:ℤ) := by
    simp_rw [←P.coordinate_sum]
    rw [sum_comm]
    have k : ∀ y ∈ P.roots, (∑ i, y i * P.B (simple i) y) = 2 :=
      fun y hy => (P.left_expand y y).symm.trans (P.mem_roots.mp hy)
    rw [sum_congr rfl k,sum_const,nsmul_eq_mul,mul_comm]
  rw [P.root_count o,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc] at e
  norm_num at e
  exact_mod_cast e

theorem trace_bound (o : P.Obtuse) {i : I}
    (m : ∀ j, (P.near (simple j)).card ≤ (P.near (simple i)).card) :
    4 * P.positiveRoots.card ≤ Nat.card I * ((P.near (simple i)).card + 4) := by
  rw [←P.trace o]
  have t := sum_le_sum (s := univ) (fun j _ => Nat.add_le_add_right (m j) 4)
  rwa [sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card] at t

end Form

end QIso.Supplement.SimplyLaced
