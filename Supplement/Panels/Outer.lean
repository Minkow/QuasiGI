import Supplement.Panels.Recognize
import Supplement.Panels.Positive
import Supplement.Panels.Factors

/-!
# Solvable outer group and the cost of all automorphisms

The root characteristic follows from containment in U. The simple
positive groups already give enough parameters to bound the aligned
subgroup by the order of the ambient group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

namespace Chambers
variable {P : Frame I K G} {p : ℕ} (D : Chambers P p) [Finite G]

variable [hp : Fact p.Prime]

include D in
theorem prime (i : I) : CharP (K i) p := by
  letI := Finite.of_injective _ (P.axis i).inj
  letI := Fintype.ofFinite (K i)
  obtain ⟨m,r⟩ := IsPGroup.iff_card.mp D.plus.isPGroup'
  have b := card_dvd_of_le (D.positive i)
  rw [Frame.pos,Axis.pos_card,r] at b
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow hp.out).mp b
  have t : k ≠ 0 := by
    intro h
    rw [h,pow_zero] at e
    exact (Finite.one_lt_card (α := K i)).ne e.symm
  have d : p ∣ Nat.card (K i) := e.symm ▸ dvd_pow_self _ t
  obtain ⟨l,y,c,w,f⟩ := FiniteField.card' (K i)
  rw [Nat.card_eq_fintype_card,f] at d
  rwa [(Nat.prime_dvd_prime_iff_eq hp.out w).mp (hp.out.dvd_of_dvd_pow d)]

abbrev torus := D.U.normalizer ⊓ D.V.normalizer

theorem index : D.both.index ≤ D.torus.index := by
  apply Opposition.index D.align
  intro g m
  exact (Opposition.mem_pair _ _).mpr ⟨move_iff.mpr m.1,move_iff.mpr m.2⟩

omit [Fact p.Prime] in
theorem separate : Nat.card D.U ^ 2 ≤ Nat.card G := by
  have h := product_bound D.disjoint (le_top : D.U ≤ ⊤) le_top
  rw [Subgroup.card_top] at h
  have e : Nat.card D.V = Nat.card D.U := move_card _ _
  rwa [e,←sq] at h

theorem bound (d : Diagram.Small P.adjacent) : Nat.card D.both ≤ Nat.card D.U ^ 2 := by
  letI : Finite I := Finite.of_injective _ P.pos_injective
  letI := Fintype.ofFinite I
  letI : ∀ i, Finite (K i) := fun i => Finite.of_injective _ (P.axis i).inj
  letI : ∀ i, CharP (K i) p := D.prime
  letI : ∀ i, Algebra (ZMod p) (K i) := fun i => ZMod.algebra (K i) p
  exact (D.permutes.square_bound d p).trans (Nat.pow_le_pow_left (P.order_in D.positive) 2)

theorem square_of_labels (h : Nat.card D.both ≤ Nat.card D.U ^ 2) :
    Nat.card (MulAut G) ≤ Nat.card G ^ 2 := by
  rw [←D.both.index_mul_card,sq]
  exact Nat.mul_le_mul (D.index.trans (Nat.le_of_dvd Nat.card_pos D.torus.index_dvd_card))
    (h.trans D.separate)

include D in
theorem square (d : Diagram.Small P.adjacent) :
    Nat.card (MulAut G) ≤ Nat.card G ^ 2 :=
  D.square_of_labels (D.bound d)

include D in
theorem outer (d : Diagram.Small P.adjacent) : IsSolvable (Factors.Out G) := by
  letI : Finite I := Finite.of_injective _ P.pos_injective
  letI : ∀ i, Finite (K i) := fun i => Finite.of_injective _ (P.axis i).inj
  letI := D.permutes.solvable d
  exact Opposition.outer D.align

end Chambers

end QIso.Supplement.Panels
