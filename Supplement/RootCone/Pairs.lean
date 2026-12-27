import Supplement.RootCone.Top
import Supplement.RootCone.Bracket

/-!
# Commuting directions away from the opposite pair

In the first grade all three transverse coordinates have
absolute value at most one. The strict separation inequality
makes the three coordinates of the second root the negatives
of those of the first.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V

theorem Between.symm {x y z : V} (h : Between x y z) : Between y x z :=
  fun f a b => h f b a

def Opposite (x y : V) := x.u = -y.u ∧ x.v = -y.v ∧ x.w = -y.w

theorem small {n : ℤ} (b : n^2 ≤ 3) : -1 ≤ n ∧ n ≤ 1 := by
  constructor
  · by_contra e
    have k : n ≤ -2 := by omega
    nlinarith
  by_contra e
  have k : 2 ≤ n := by omega
  nlinarith

variable {x y : V}

theorem Layer.one (h : x.Layer) : x.u^2 ≤ 3 ∧ x.v^2 ≤ 3 ∧ x.w^2 ≤ 3 := by
  have u := sq_nonneg x.u
  have v := sq_nonneg x.v
  have w := sq_nonneg x.w
  have a := h.bounds.2
  omega

theorem Layer.opposite (a : x.Layer) (b : y.Layer) (m : Between x y highest) : Opposite x y := by
  have test (r s t : ℤ) (p : (r*x.u+s*x.v+t*x.w)^2 ≤ 3)
      (q : (r*y.u+s*y.v+t*y.w)^2 ≤ 3) :
      r*x.u+s*x.v+t*x.w = -(r*y.u+s*y.v+t*y.w) := by
    have i := a.strict b m r s t
    have j := b.strict a m.symm r s t
    have k := a.strict b m (-r) (-s) (-t)
    have l := b.strict a m.symm (-r) (-s) (-t)
    simp only [neg_mul] at k l
    have p' := small p
    have q' := small q
    omega
  exact ⟨by simpa using test 1 0 0 (by simpa using a.one.1) (by simpa using b.one.1),
    by simpa using test 0 1 0 (by simpa using a.one.2.1) (by simpa using b.one.2.1),
    by simpa using test 0 0 1 (by simpa using a.one.2.2) (by simpa using b.one.2.2)⟩

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem central_range {x y : V} (a : x.Layer) (b : y.Layer) :
    ⁅T.U x,T.U y⁆ ≤ T.U V.highest := by
  apply T.bracket h p a.pos b.pos
  intro z k l m n
  rw [a.support b k l m n]

theorem off {x y : V} (a : x.Layer) (b : y.Layer) (e : ¬V.Opposite x y) :
    ⁅T.U x,T.U y⁆ = ⊥ := by
  apply eq_bot_iff.mpr
  apply T.bracket h p a.pos b.pos
  intro z k l m n
  have r := a.support b k l m n
  exact (e (a.opposite b (r ▸ n))).elim

end Data

end QIso.Supplement.TwoLengths
