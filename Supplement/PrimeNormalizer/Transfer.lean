import Mathlib.GroupTheory.Transfer
import Supplement.Gallery.Motion

/-!
# Two primes obstruct a normal complement

A normalizer with order prime to p cannot surject onto a
nontrivial p-group. By the Frattini argument this rules out a
normal p-complement and hence a central Sylow normalizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime]
variable [Finite G]

theorem noncentral [Fact q.Prime] (P : Sylow p G) (Q : Sylow q G)
    (s : Nat.card P = p) (b : ¬ p ∣ Nat.card (Q : Subgroup G).normalizer) :
    ¬ (P : Subgroup G).normalizer ≤ centralizer (P : Set G) := by
  intro h
  let N := (MonoidHom.transferSylow P h).ker
  have e : N.index = p := (MonoidHom.ker_transferSylow_isComplement' P h).symm.index_eq_card.trans s
  have d := (Q : Subgroup G).le_normalizer
  have m : (Q : Subgroup G) ≤ N := by
    intro x t
    apply MonoidHom.mem_ker.mpr
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr b)
      (dvd_trans (_root_.orderOf_dvd_natCard _) (dvd_of_eq s))
      ((orderOf_map_dvd _ _).trans ((Q : Subgroup G).normalizer.orderOf_dvd_natCard (d t)))
  have y := N.relIndex_dvd_card (Q : Subgroup G).normalizer
  rw [←relIndex_sup_right, Sylow.normalizer_sup_eq_top' Q m,relIndex_top_right,e] at y
  exact b y

theorem residue (P : Sylow p G) :
    (P : Subgroup G).normalizer.index ≡ 1 [MOD p] := by
  rw [←Sylow.card_eq_index_normalizer P]
  exact card_sylow_modEq_one p G

end QIso.Supplement.Witt
