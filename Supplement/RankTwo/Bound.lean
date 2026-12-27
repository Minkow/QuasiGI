import Supplement.RankTwo.Outer
import Supplement.SmallDegree.Shape
import Supplement.SmallDegree.Prime

/-!
# Automorphism orders for four-dimensional symplectic models

The two incidence types account for an index of at most two.
At order five we use the triviality of the field automorphism
to stay below the small-action cutoff.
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

open FullDegree Index
variable [Finite K] [Finite V]

theorem bound (d : finrank K V = 4) (s : LowPolar.SplitCase O) (q : 2 < Nat.card K) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤
      2 * ((Nat.card K-1) * Nat.card K ^ 10) ∧
    (Nat.card K ≤ 5 → Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 2^26) := by
  letI := Implementer.finiteLinear K V
  have h : Nat.card (fullGroup O) ≤ Nat.card K ^ 10 := by
    have e := SmallDegree.isom_bits O
    rw [d] at e
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul]
    exact e
  have m := (similitudes O (.inr ⟨d,s,q⟩)).trans h
  have b := (field_units (Recognition.Derived O)).trans (Nat.mul_le_mul_left _ m)
  rw [Nat.card_units] at b
  have c := (Faces.semi O).index_mul_card.ge.trans (Nat.mul_le_mul (index d s q) b)
  refine ⟨c,fun e => ?_⟩
  by_cases z : Nat.card K = 5
  · have p : (Nat.card K).Prime := by rw [z]; decide
    have a := field_labels (Recognition.Derived O) (fun _ => ())
      (fun f g _ => RingEquiv.ext fun x =>
        (SmallDegree.prime_fixed p f x).trans (SmallDegree.prime_fixed p g x).symm)
    rw [show Nat.card Unit = 1 from Nat.card_unique,one_mul] at a
    have j := (Faces.semi O).index_mul_card.ge.trans
      (Nat.mul_le_mul (index d s q) (a.trans m))
    rw [z] at j
    exact j.trans (by decide)
  have l : Nat.card K ≤ 4 := by omega
  exact c.trans ((Nat.mul_le_mul_left _
    (Nat.mul_le_mul (by omega : Nat.card K-1 ≤ 3) (Nat.pow_le_pow_left l 10))).trans
      (by decide))

end QIso.Supplement.RankTwo
