import Supplement.Unital.Endpoint

/-!
# Sylow subgroups of a projective unitary three-space

The index upstairs is prime to the defining characteristic. Its
divisor downstairs is also prime to it. The image has full size
by the separate central intersection argument.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Unital
open Module Submodule Subgroup Isometry PolarPair SmallRank
open Polar hiding step
open Recognition Trim LowPolar Hyperbolic FullDegree
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type v} [Group T]

namespace Frame
variable (A : Frame O) [Finite K] [Finite V]

open SmallDegree
local notation "P₀" => A.pair
local notation "R" => A.pair.part.rest
local notation "U" => FullDegree.group A.pair
local notation "D" => Recognition.Derived O

variable (e : T ≃* Projectivization (fullGroup O))

def π : D →* T := e.symm.toMonoidHom.comp (QuotientGroup.mk' (center D))

omit [Finite K] [Finite V] in
theorem π_onto : Function.Surjective (π e) :=
  e.symm.surjective.comp QuotientGroup.mk_surjective

omit [Finite K] [Finite V] in
theorem π_central {g : D} (h : π e g = 1) : g ∈ center D :=
  (QuotientGroup.eq_one_iff _).mp (e.symm.injective (h.trans (map_one e.symm).symm))

def embed : U →* T := (π e).comp (FullDegree.group P₀).subtype

theorem injective : Function.Injective (A.embed e) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro x m
  exact Subgroup.mem_bot.mpr (Subtype.ext (A.central_free x.property (π_central e m)))

def root : Subgroup T := (FullDegree.group P₀).map (π e)

omit [Finite K] in
theorem range : (A.embed e).range = A.root e := by
  rw [embed,MonoidHom.range_comp,Subgroup.range_subtype,root]

def rootEquiv : U ≃* A.root e :=
  (MonoidHom.ofInjective (A.injective e)).trans (MulEquiv.subgroupCongr (A.range e))

theorem root_card : Nat.card (A.root e) = Nat.card K * width O := by
  rw [← Nat.card_congr (A.rootEquiv e).toEquiv,A.translations_order]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem power : IsPGroup p U := by
  have prime : p.Prime := Fact.out
  obtain ⟨k,_,q⟩ := field_power (K := K) p
  have d : width O ∣ Nat.card K := by rw [A.square,sq]; exact dvd_mul_right _ _
  obtain ⟨f,_,w⟩ := (Nat.dvd_prime_pow prime).mp (d.trans q.dvd)
  apply IsPGroup.of_card (n := k+f)
  rw [A.translations_order,q,w,pow_add]

theorem coprime : ¬ p ∣ (A.root e).index := by
  have prime : p.Prime := Fact.out
  have b : p ∣ Nat.card K := by
    obtain ⟨k,m,q⟩ := field_power (K := K) p
    rw [q]
    exact dvd_pow_self _ m.ne'
  letI := Implementer.finiteLinear K V
  have h := (FullDegree.group P₀).index_mul_card
  rw [A.order] at h
  have a := A.translations_order
  rw [←a] at h
  have r := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := U)) h
  intro l
  have k := l.trans ((FullDegree.group P₀).index_map_dvd (π_onto e))
  rw [r,prime.dvd_mul] at k
  rcases k with i|i
  · apply prime.not_dvd_one
    apply (Nat.dvd_add_right i).mp
    rwa [Nat.sub_add_cancel (Nat.card_pos (α := K))]
  rw [a] at i
  exact prime.not_dvd_one ((Nat.dvd_add_right (b.trans (dvd_mul_right _ _))).mp i)

def sylow : Sylow p T :=
  ((A.power p).map (π e)).toSylow (A.coprime e p)

end Frame
end QIso.Supplement.Unital
