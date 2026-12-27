import Supplement.Unital.Automorphisms
import Supplement.Unital.Degree
import Supplement.Primitive.Compatibility
import Supplement.FiveDegree.Cost

/-!
# The unitary three-space in the residual hypotheses

For a large acting group the fixed field has at least seven elements.
The quadratic degree bound then absorbs the automorphism order.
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

open Primitive Factors

def Image (T : Type v) [Group T] : Prop :=
  ∃ (K V : Type v) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : Finite V) (O : Model K V),
    finrank K V = 3 ∧ Twisted O.s ∧ Nonempty (T ≃* Projectivization (fullGroup O))

theorem cost {r d a : ℕ} (b : a ≤ (1+r^3)^2 * (r^2*r^2))
    (j : 2^26 < a) (l : r^2 ≤ d) : ComponentCost d (lg a) := by
  have k : 7 ≤ r := by
    by_contra! h
    have v : r ≤ 6 := by omega
    have t := Nat.pow_le_pow_left v 2
    exact j.not_ge (b.trans ((Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.pow_le_pow_left v 3) 1) 2)
      (Nat.mul_le_mul t t)).trans (by decide)))
  have v : 1 ≤ r^3 := Nat.one_le_pow 3 r (by omega)
  have m : a ≤ 4*r^10 := by
    apply b.trans
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (by omega : 1+r^3 ≤ 2*r^3) 2))
    exact le_of_eq (by ring)
  have z : 7^2 ≤ d := (Nat.pow_le_pow_left k 2).trans l
  have u : a ≤ d^6 := by
    apply m.trans
    apply le_trans _ (Nat.pow_le_pow_left l 6)
    rw [←pow_mul,show 2*6 = 2+10 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 7^2).trans (Nat.pow_le_pow_left k 2))
  exact ⟨fun _ => FiveDegree.from_power (e := 5) (by omega) u (by omega),
    fun _ => False.elim (by omega)⟩

variable [Finite T] [IsSimpleGroup T]

theorem Image.outer (w : Image T) (na : Diagonal.Nonabelian T) :
    IsSolvable (Factors.Out T) := by
  obtain ⟨K,V,_,_,_,_,_,O,d,h,⟨e⟩⟩ := w
  letI := Fintype.ofFinite K
  obtain ⟨p,_,_,n,_⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨n⟩
  exact (choose d h).some.outer e p na

theorem Image.component {X : Type w} [Finite X] (w : Image T) (na : Diagonal.Nonabelian T)
    (J : Subgroup (MulAut T)) (h : ContainsInner J)
    (ρ : J →* Equiv.Perm X) (i : Function.Injective ρ) (j : 2^26 < Nat.card J) :
    ComponentCost (Nat.card X) (bits J) := by
  obtain ⟨K,V,_,_,_,_,_,O,d,s,⟨e⟩⟩ := w
  letI := Fintype.ofFinite K
  obtain ⟨p,_,_,n,_⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨n⟩
  let A := (choose d s).some
  exact cost (J.card_le_card_group.trans (A.count e p na)) j
    (A.degree e (ρ.comp (Primitive.inside h)) (i.comp (inside_injective h na)))

end QIso.Supplement.Unital
