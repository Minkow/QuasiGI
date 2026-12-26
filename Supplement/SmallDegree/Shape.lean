import Supplement.SmallDegree.Recurrence

/-!
# An order bound using the singular level

Keep the singular count in the first two choices of a hyperbolic
pair. On the last plane the triangular bound on the isometry group
suffices, whether or not it contains a singular direction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

def topFour (q : ℕ) := (q-1)*q^2 + q*(2*q-1)
def topSix (q : ℕ) := (q-1)*q^4 + q*topFour q
def narrowSix (q : ℕ) := topSix q * (q^4 * (topFour q * (q^2 * q^3)))

variable [Finite K] [Finite V]

theorem plane_top (h : width O = 1) (d : finrank K V = 2) :
    Nat.card (Shell O 0) ≤ 2 * Nat.card K - 1 := by
  have a : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases s : ∃ x : Shell O 0, x.val ≠ 0
  · obtain ⟨x,n⟩ := s
    have b : Singular O x.val := ⟨x.property.1.trans (O.B.zero_right _),
      x.property.2.trans (q_origin O)⟩
    obtain ⟨y,l⟩ := O.unit n
    obtain ⟨c,t,j,k⟩ := O.adjust b.1 b.2 l
    let P : Pair O := ⟨_,_,b.1,j,t,b.2,k⟩
    have m : Nat.card (Shell P.residual 0) ≤ Nat.card P.part.rest :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have r := P.rank
    rw [Module.natCard_eq_pow_finrank (K := K) (V := P.part.rest),
      show finrank K P.part.rest = 0 by omega,pow_zero] at m
    rw [singular_count P,h,d,show 2-2 = 0 from rfl,pow_zero,mul_one,mul_one]
    have := Nat.mul_le_mul_left (Nat.card K) m
    rw [mul_one] at this
    omega
  push_neg at s
  haveI : Subsingleton (Shell O 0) := ⟨fun x y => Subtype.ext ((s x).trans (s y).symm)⟩
  letI : Nonempty (Shell O 0) := ⟨⟨0,rfl,rfl⟩⟩
  rw [Nat.card_unique]
  omega

theorem isom_bits (O : Model K V) :
    Nat.card (fullGroup O)^2 ≤ Nat.card K ^ (finrank K V * (finrank K V + 1)) := by
  letI := Implementer.finiteLinear K V
  exact (Nat.pow_le_pow_left (Subgroup.card_le_of_le
    (show fullGroup O ≤ O.B.iso from inf_le_left)) 2).trans (form_order O.B)

theorem four_top (h : width O = 1) (d : finrank K V = 4) :
    Nat.card (Shell O 0) ≤ topFour (Nat.card K) ∧
      Nat.card (fullGroup O) ≤ topFour (Nat.card K) * (Nat.card K ^ 2 * Nat.card K ^ 3) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have r : finrank K P.part.rest = 2 := by have := P.rank; omega
  have a : Nat.card (Shell O 0) ≤ topFour (Nat.card K) := by
    rw [singular_count P,h,d,mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (plane_top (O := P.residual) h r)) _
  have b : Nat.card (fullGroup P.residual) ≤ Nat.card K ^ 3 := by
    have e := isom_bits P.residual
    rw [r] at e
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega) (by rw [←pow_mul]; exact e)
  refine ⟨a,(peel_level P h).trans ?_⟩
  rw [d]
  exact Nat.mul_le_mul a (Nat.mul_le_mul_left _ b)

theorem six_top (h : width O = 1) (d : finrank K V = 6) :
    Nat.card (fullGroup O) ≤ narrowSix (Nat.card K) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  have r : finrank K P.part.rest = 4 := by have := P.rank; omega
  obtain ⟨s,t⟩ := four_top (O := P.residual) h r
  have a : Nat.card (Shell O 0) ≤ topSix (Nat.card K) := by
    rw [singular_count P,h,d,mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ s) _
  apply (peel_level P h).trans
  rw [d]
  exact Nat.mul_le_mul a (Nat.mul_le_mul_left _ t)

end QIso.Supplement.SmallDegree
