import Supplement.NormCircle.Basis

/-!
# One power separates the diagonal and the rotation

For q the field size take 2m = q(q+1). The rotation is killed
by m, while the square of any scalar is unchanged. This choice
works in odd and even characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.NormCircle
open Module Subgroup
universe v
variable {K : Type v} [Field K] {c d : K}

open Polar Isometry
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {X : Type v} [AddCommGroup X] [Module K X]
  {P : Pair O} {g : V ≃ₗ[K] V}

open LowPolar RankOne

theorem separation [Finite K] (x : Kˣ) :
    ∃ m : ℕ, Nat.card K + 1 ∣ 2*m ∧ (x^2)^m = x^2 := by
  obtain ⟨m,e⟩ := Nat.even_mul_succ_self (Nat.card K)
  rw [←two_mul] at e
  have u : x^(Nat.card K) = x := by
    letI := Fintype.ofFinite K
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,Nat.card_eq_fintype_card,FiniteField.pow_card])
  refine ⟨m,?_,?_⟩
  · rw [←e]
    exact dvd_mul_left _ _
  rw [←pow_mul,←e,pow_mul,u,pow_succ,u,sq]

theorem Rotor.comm (b : Rotor P g) (t : Kˣ) : Commute (axis P t) g :=
  (FixedPair.transport P P (Recognition.inside O b.mem)
    (b.first.trans (one_smul K _).symm) (b.second.trans (one_smul K _).symm)
    one_ne_zero one_ne_zero t).symm

theorem Rotor.join [Finite K] (b : Rotor P g) :
    ∃ t : Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V), t.val ∈ H →
      Axes P H ∧ g ∈ H := by
  obtain ⟨x,h⟩ := IsCyclic.exists_monoid_generator (α := fixedUnits O.s)
  have p := LowPolar.derived P x.val (FixedPair.unit_fixed x)
  let a := axis P (x.val^2)
  refine ⟨⟨a*g,mul_mem p b.mem⟩,fun H u => ?_⟩
  obtain ⟨m,z,w⟩ := separation x.val
  change a*g ∈ H at u
  have l := H.pow_mem u m
  unfold a at l
  rw [(b.comm _).mul_pow,b.power m z,mul_one,←map_pow,w] at l
  exact ⟨axes_of_generator P h l,(H.mul_mem_cancel_left l).mp u⟩

end QIso.Supplement.NormCircle
