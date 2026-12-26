import Supplement.LowPolar.RankOne
import Supplement.RankOne.Plane
import Supplement.RankOne.Generators
import Supplement.SmallRank.Four

/-!
# Two partners for one singular vector

A nonzero vector in the complement gives a second partner in
dimension at least three. In a hyperbolic plane use a nonzero
admissible coefficient when available.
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

omit [Finite K] [Finite V] in
theorem scalar_partner (P : Pair O) {a : K} (n : a ≠ 0) (s : Admissible O a) :
    Partners O := by
  have l := (admissible_iff (O := O) ⟨P.uu,P.qu⟩ ⟨P.vv,P.qv⟩ P.vu a).mpr s
  have b : O.B (P.v + a • P.u) P.u = 1 := by
    rw [O.B.add_left,P.vu,O.B.scale_left,P.uu,mul_zero,add_zero]
  refine ⟨P,⟨P.u,P.v + a • P.u,P.uu,l.1,b,P.qu,l.2⟩,rfl,?_⟩
  change P.v ≠ P.v + a • P.u
  exact fun e => (smul_ne_zero n (pair_nz P).1) (add_eq_left.mp e.symm)

variable [Finite T] [IsSimpleGroup T]

theorem split_two (d : finrank K V = 2) (s : SplitCase O) (large : 16 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) : Threshold.Test T := by
  obtain ⟨C⟩ := full_chart s 1 (by omega)
  obtain ⟨_,p,l⟩ := RankOne.partner_parameter (SmallRank.planePair C 0) s
  obtain ⟨P,Q,a,b⟩ := scalar_partner (SmallRank.planePair C 0) p l
  exact (RankOne.plane C d s large e).test le_rfl
    (rank_one P Q a b e d.ge (by omega) (by omega))

theorem four_chart (C : Chart O 2) (dim : finrank K V = 4)
    (large : 4 < Nat.card K) (e : T ≃* Projectivization (fullGroup O)) : Threshold.Test T :=
  (SmallRank.four C dim large e).test le_rfl (two_chart C e large (by rw [dim]; decide))

theorem three_four (lo : 3 ≤ finrank K V) (hi : finrank K V ≤ 4)
    (large : 4 < Nat.card K) (e : T ≃* Projectivization (fullGroup O)) : Threshold.Test T := by
  by_cases t : finrank K V = 4 ∧ Hyperbolic.Twisted O.s
  · obtain ⟨A⟩ := full_chart (O := O) (Or.inl t.2) 2 (by omega)
    exact four_chart A t.1 large e
  obtain ⟨n,C,few,ani⟩ := PolarPair.maximal_chart O
  have z := C.rank
  by_cases h : n = 2
  · subst n
    exact four_chart C (by omega) large e
  have y : n = 1 := by omega
  subst n
  have k := RankOne.generators C (by omega) few ani
    (fun b => by have : finrank K V ≠ 4 := fun u => t ⟨u,b⟩; omega) large e
  obtain ⟨P,Q,a,b⟩ := complement (SmallRank.planePair C 0) lo
  apply k.test le_rfl (rank_one P Q a b e (by omega) hi ?_)
  intro r
  exact ⟨fun x => by_contradiction fun c => t ⟨r,x,c⟩,fun f => by have := ani.empty f; omega⟩

end QIso.Supplement.LowPolar
