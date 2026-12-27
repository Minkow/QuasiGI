import Supplement.OrbitCost.Strong
import Supplement.Panels.Covered

/-!
# Accounting for unequal parameter fields

N measures all the positive parameters over the ground field,
while r measures only the simple ones. The position count need
not use the same coordinates as the positive group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels.Chambers
open Subgroup Equiv Hexagon
universe u v w t
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G} {p : ℕ} {D : Chambers P p}

variable [Fintype I]

structure Sizes (D : Chambers P p) (q N r : ℕ) : Prop where
  rank : Nat.card I ≤ 4
  strong : D.Strong
  positive : Nat.card D.U ≤ q ^ N
  positions : Nat.card D.positions ≤ q ^ N
  simple : (∏ i, Nat.card (K i)) ≤ q ^ r

namespace Sizes
variable {q N r : ℕ} (C : D.Sizes q N r) [Finite G] [Fact p.Prime]
include C

theorem outer : IsSolvable (Factors.Out G) :=
  D.four_outer C.rank

theorem count : Nat.card (MulAut G) ≤ q ^ (3*N + 2*r) := by
  have a := D.index.trans C.strong.cost
  have b := a.trans (Nat.mul_le_mul (Nat.pow_le_pow_left C.positive 2) C.positions)
  have d := (D.four_labels C.rank).trans (Nat.pow_le_pow_left C.simple 2)
  rw [←D.both.index_mul_card]
  apply (Nat.mul_le_mul b d).trans_eq
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  congr 1
  omega

end Sizes

theorem covered_four {J : Type} {M : J → Type v} [∀ i, Field (M i)]
    {E : Frame J M G} [hp : Fact p.Prime] (D : Chambers E p)
    (h : Nat.card J ≤ 4) : Covered G :=
  ⟨J,M,inferInstance,E,p,hp.out,Or.inr h,⟨D⟩⟩

end QIso.Supplement.Panels.Chambers
