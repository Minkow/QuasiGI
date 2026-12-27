import Supplement.RankTwo.Matrices
import Supplement.RankTwo.Outer
import Supplement.FiveDegree.Fields

/-!
# Counting field and graph actions in dimension four

For fixed field sizes two and three there are at most two field
automorphisms. For larger fixed fields the extension degree of
the full field is at most the size of the fixed field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open Hyperbolic Index

theorem square_le {r : ℕ} (h : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ _ n]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    nlinarith

variable [Finite V] [Finite K]

theorem unitary_order (P : Pair O) (d : finrank K V = 4) (q : 2 < Nat.card K)
    (t : Twisted O.s) :
    (width O ≤ 3 → Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 2^26) ∧
    (4 ≤ width O → Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 2*width O^16) := by
  letI := Implementer.finiteLinear K V
  have e := FiveDegree.width_square P t
  have m := matrices P d q t
  have i := index d (Or.inl t) q
  constructor
  · intro h
    have a : Nat.card K = 4 ∨ Nat.card K = 9 := by
      by_cases w : width O = 3
      · exact Or.inr (by rw [e,w]; decide)
      have l : width O = 2 := by
        by_contra z
        have k := (Nat.pow_le_pow_left (by omega : width O ≤ 1) 2)
        omega
      exact Or.inl (by rw [e,l]; decide)
    have f := FiveDegree.field_bound O (b := 2)
      (fun p n b r => FiveDegree.room_two p n b (by rw [r]; exact a))
    exact (Faces.semi O).index_mul_card.ge.trans ((Nat.mul_le_mul i
      (f.trans (Nat.mul_le_mul_left _ (m.trans (Nat.pow_le_pow_left h _))))).trans (by decide))
  intro h
  have f := FiveDegree.field_bound O (b := width O) (by
    intro p n b r
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left b n).trans ((r.trans e).le.trans (square_le h))))
  rw [pow_succ' _ 15]
  exact (Faces.semi O).index_mul_card.ge.trans
    (Nat.mul_le_mul i (f.trans (Nat.mul_le_mul_left _ m)))

end QIso.Supplement.RankTwo
