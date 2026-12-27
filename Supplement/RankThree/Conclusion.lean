import Supplement.RankThree.Scalar
import Supplement.RankThree.Orthogonal
import Supplement.RankThree.Tilt
import Supplement.RankTwo.Fourth
import Supplement.SmallDegree.Prime

/-!
# Two generators on three hyperbolic planes

The square-diagonal argument covers large fixed fields. Over
smaller fixed fields separate the local rotation and a unipotent
by powers. In the binary alternating case the roles are reversed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankThree
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
open Recognition Trim FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {C : Chart O 3} {i j k : Fin 3}
  {H : Subgroup (V ≃ₗ[K] V)} {g h : V ≃ₗ[K] V} {a b : K}

variable [Finite K] [Finite V] {T : Type v} [Group T] [IsSimpleGroup T]

omit [Finite V] in
theorem small (C : Chart O 3) (s : ¬ FixedPair.Enough O.s) (f : Flat O)
    (k : (2 : K) = 0) : Nat.card K = 2 := by
  let b (a : Kˣ) : LowPolar.fixedUnits O.s :=
    ⟨a,(Hyperbolic.divU_iff _ _).mpr (RankTwo.identity (SmallRank.planePair C 0) f _)⟩
  have h := Nat.card_le_card_of_injective b
    (fun _ _ e => congrArg (fun t : LowPolar.fixedUnits O.s => t.val) e)
  rw [Nat.card_units] at h
  unfold FixedPair.Enough at s
  have p : 1 < Nat.card K := Finite.one_lt_card
  by_contra n
  have q : Nat.card K = 3 := by omega
  exact SmallDegree.prime_odd (by rw [q]; decide : (Nat.card K).Prime) (by omega) k

theorem pair (C : Chart O 3) (d : finrank K V = 6) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  by_cases s : FixedPair.Enough O.s
  · exact FixedPair.pair (by omega) d.le s e
  by_cases z : FixedPair.NoLong O
  · exact without_long C d z e
  by_cases r : ¬ Flat O ∨ (2 : K) ≠ 0
  · exact with_long C d z r e
  push Not at r
  exact binary_pair C d (small C s r.1 r.2) r.1 e

end QIso.Supplement.RankThree
