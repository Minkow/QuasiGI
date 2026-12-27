import Supplement.EightRoots.Sylow
import Supplement.Chamber.Panel

/-!
# The opposite part of a panel

A panel contains one Borel coset and at most one further
coset per element of its positive root group. Divisibility
eliminates the extra coset after taking the opposite slice.
The argument allows a nonabelian root group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon MulAction
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

def Link.panel (P : Link S G) (i : Bool) := (P.borel : Set G) ∪ P.cell (P.turn i)

namespace Link.Intervals
variable (D : P.Intervals) [Finite F] [Finite G]
include D

theorem panel_le (i : Bool) :
    P.borel ⊔ P.neg i ≤ stabilizer G (P.panel i) := by
  let H := stabilizer G (P.panel i)
  have b : P.borel ≤ H := by
    intro z h
    apply Gallery.stable
    rintro _ (m|m)
    · exact Or.inl (P.borel.mul_mem h m)
    exact Or.inr (P.left h m)
  have s : P.turn i ∈ H := by
    apply Gallery.stable
    rintro x (t|t)
    · exact Or.inr (P.back (P.contains _) t)
    rcases D.cross i t (Or.inr (move_le (P.turn i) (D.pos_le i))) with h|h
    · rw [P.square,P.initial] at h
      exact Or.inl h
    exact Or.inr h
  exact sup_le b ((move_le (P.turn i) ((D.pos_le i).trans (P.U_le.trans b))).trans
    (move_iff.mpr (le_normalizer s)).le)

theorem panel_size (i : Bool) : Nat.card (P.borel ⊔ P.neg i : Subgroup G) ≤
    (1 + Nat.card (P.pos i)) * Nat.card P.borel := by
  let f (z : P.pos i × P.borel) := z.1.val * P.turn i * z.2.val
  have sub : (↑(P.borel ⊔ P.neg i) : Set G) ⊆ (P.borel : Set G) ∪ Set.range f := by
    intro x h
    have a : x*1 ∈ x • P.panel i :=
      Set.mem_smul_set.mpr ⟨1,Or.inl P.borel.one_mem,rfl⟩
    rw [mul_one,mem_stabilizer_iff.mp (D.panel_le i h)] at a
    rcases a with m|⟨b,m,c,n,rfl⟩
    · exact Or.inl m
    obtain ⟨r,k,y,v,e⟩ := D.opposite_fold i m
    rw [e,mul_assoc (r*P.turn i)]
    exact Or.inr ⟨(⟨r,k⟩,⟨_,P.borel.mul_mem v n⟩),rfl⟩
  have u : Nat.card (Set.range f) ≤ Nat.card (P.pos i × P.borel) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  rw [add_mul,one_mul,←Nat.card_prod]
  exact ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)).trans (Nat.add_le_add le_rfl u)

theorem recover (i : Bool) : P.V ⊓ (P.borel ⊔ P.neg i) = P.neg i := by
  apply slice_exact (le_inf (D.neg_le i) le_sup_right)
  · rw [P.neg_size]
    exact P.nontrivial i
  rw [P.neg_size]
  exact slice_bound D.polar le_sup_left (D.panel_size i)

end Link.Intervals

end QIso.Supplement.Octagon
