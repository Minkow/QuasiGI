import Supplement.LowPolar.RankOne
import Supplement.NormCircle.Conclusion
import Supplement.AutomorphismCounts

/-!
# Two partners for one singular vector

A nonzero vector in the complement gives a second partner in
dimension at least three. On two hyperbolic pairs the joint
order estimate applies directly.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open Recognition

def Partners (O : Model K V) := ∃ P Q : Pair O, P.u = Q.u ∧ P.v ≠ Q.v

omit [Finite K] in
theorem complement (P : Pair O) (d : 3 ≤ finrank K V) : Partners O := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := finrank_pos_iff.mp (show 0 < finrank K P.part.rest by rw [P.rank] at d; omega)
  obtain ⟨z,nz⟩ := exists_ne (0 : P.part.rest)
  have r := (P.part.orth _).mp z.property
  have a : O.B z P.u = 0 := by
    apply O.B.flip_zero
    have f := r (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) z = 0 at f
    rwa [one_smul,zero_smul,add_zero] at f
  have b : O.B z P.v = 0 := by
    apply O.B.flip_zero
    have f := r (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) z = 0 at f
    rwa [zero_smul,one_smul,zero_add] at f
  obtain ⟨c,s⟩ := chart_exists P a b
  refine ⟨P,⟨P.u,chart P z c,P.uu,s.1,chart_unit P a c,P.qu,s.2⟩,rfl,?_⟩
  change P.v ≠ chart P z c
  intro t
  have h := chart_coeff P b c
  rw [←t,P.vv] at h
  rw [chart,←h,zero_smul,add_zero] at t
  exact nz (Subtype.ext (add_eq_right.mp t.symm))

variable [Finite T] [IsSimpleGroup T]

theorem bounded (lo : 3 ≤ finrank K V) (hi : finrank K V ≤ 6) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) (na : Diagonal.Nonabelian T) :
    Threshold.Test T := by
  rcases le_or_gt (Nat.card (fixedUnits O.s)) 2 with r|r
  · exact small_fixed hi large r e na
  have aut := Index.aut_pair (NormCircle.small lo hi (Or.inr r) e)
  suffices z : ∃ t : T, Nat.card T ^ 2 ≤ Threshold.height t ^ 40 from
    ⟨z.choose,aut.trans z.choose_spec⟩
  by_cases t : Nonempty (Chart O 2)
  · exact two_chart t.some e large
      ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul hi (Nat.succ_le_succ hi))).trans (by decide))
  obtain ⟨P,Q,a,b⟩ := complement (SmallRank.planePair
    (PolarIndex.chart O 1 (by omega)).some 0) lo
  have s : finrank K V ≤ 4 := by
    by_contra! q
    exact t (PolarIndex.chart O 2 (by omega))
  apply rank_one P Q a b e s
  intro q x
  by_contra f
  exact t (full_chart (Or.inl ⟨x,f⟩) 2 (by omega))

end QIso.Supplement.LowPolar
