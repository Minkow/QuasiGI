import Supplement.EightRoots.Trim
import Supplement.Gallery.Intersection

/-!
# Determining the order and the opposite intersection

At a crossing the intersection loses exactly the order of the
root just crossed. After four pairs of crossings, the elementary
upper bound forces disjointness and exact order simultaneously.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

theorem factor (i : Bool) {W : Subgroup G} (k : P.pos i ≤ W) :
    Nat.card (P.U ⊓ W : Subgroup G) =
      Nat.card (P.pos i) * Nat.card (P.rest i ⊓ W : Subgroup G) := by
  apply Gallery.product_card (le_inf (D.pos_le i) k) (inf_le_inf_right W (D.rest_le i))
  · intro x p r
    exact mem_bot.mp ((D.disjoint_end i).le (show x ∈ P.pos i ⊓ P.rest i from ⟨p,r.1⟩))
  rintro x ⟨h,m⟩
  obtain ⟨y,c,z,l,rfl⟩ := D.remove i h
  exact ⟨y,c,z,⟨l,(W.mul_mem_cancel_left (k c)).mp m⟩,rfl⟩

abbrev overlap (P : Link S G) (i : Bool) (j : ℕ) := P.U ⊓ move (P.word i j) P.U

theorem crossing (i : Bool) {j : ℕ} (h : j < 8) :
    Nat.card (overlap P (!i) j) = Nat.card (P.pos i) * Nat.card (overlap P i (j+1)) := by
  let W := move (P.word (!i) j) P.U
  have v : IsPGroup 2 (move (P.word i (j+1)) P.U) :=
    D.primary.map (MulAut.conj _).toMonoidHom
  have a := D.trim i v (D.descent i h)
  have e : overlap P i (j+1) = move (P.turn i) (P.rest i ⊓ W) := by
    rw [show move (P.turn i) (P.rest i ⊓ W) =
      move (P.turn i) (P.rest i) ⊓ move (P.turn i) W from aut_inf _ _ _,
      move_iff.mpr (D.stable i)]
    unfold overlap
    rw [P.step,move_mul] at a ⊢
    exact le_antisymm (le_inf a inf_le_right) (inf_le_inf_right _ (D.rest_le i))
  rw [e,move_card]
  exact D.factor i (D.ascent i h)

theorem distance {n : ℕ} (h : 2*n ≤ 8) :
    Nat.card P.U = (Nat.card F ^ 2 * Nat.card F)^n * Nat.card (overlap P true (2*n)) := by
  induction n with
  | zero => simp [overlap]
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    have a := D.crossing false (by omega : 2*n < 8)
    have b := D.crossing true (by omega : 2*n+1 < 8)
    simp only [Link.pos_size,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at a b
    rw [ih (by omega),a,b,pow_succ _ n,←mul_assoc (Nat.card F ^ 2),←mul_assoc]

theorem finish : Nat.card P.U = Nat.card F ^ 12 * Nat.card (P.U ⊓ P.V : Subgroup G) := by
  have h := D.distance (by decide : 2*4 ≤ 8)
  rw [←pow_succ,←pow_mul] at h
  unfold overlap at h
  rw [P.longest] at h
  exact h

theorem disjoint : P.U ⊓ P.V = ⊥ := by
  have h := D.upper
  rw [D.finish] at h
  apply card_eq_one.mp
  exact le_antisymm (Nat.le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm)
    (pow_pos Nat.card_pos _)) Nat.card_pos

theorem cardinal : Nat.card P.U = Nat.card F ^ 12 := by
  have h := D.finish
  rwa [D.disjoint,card_bot,mul_one] at h

end Link.Intervals

end QIso.Supplement.Octagon
