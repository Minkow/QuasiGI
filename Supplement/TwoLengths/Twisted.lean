import Supplement.TwoLengths.Prices

/-!
# Quadratic parameters

The extension has a nonidentity unit even when the ground
field has two elements. Its dimension supplies both powers in
the counting argument and the norm supplies the long multiplier.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
variable [Algebra F K] [Finite F] [Finite K] {P : Frame F K G}

omit [Finite F] in
theorem quadratic_size (d : Module.finrank F K = 2) :
    Nat.card K = (Nat.card F)^2 := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := K),d]

theorem units (d : Module.finrank F K = 2) : Nontrivial Kˣ := by
  apply Finite.one_lt_card_iff_nontrivial.mp
  have a : 2 ≤ Nat.card F := Finite.one_lt_card
  have b := Nat.pow_le_pow_left a 2
  rw [Nat.card_units,quadratic_size d]
  omega

namespace Data
variable (T : Data P)
include T

theorem twisted_pair (d : Module.finrank F K = 2) (c : (axes P).Twisted) :
    ∃ x y : G, closure {x,y} = ⊤ := by
  letI := units d
  exact c.pair T.rotation

variable [Finite G] [IsSimpleGroup G]

theorem twisted_sizes (d : Module.finrank F K = 2) (c : (axes P).Twisted) :
    ∃ E : Panels.Chambers P (ringChar F), E.Sizes (Nat.card F) 36 6 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  letI := Gallery.extend_char F K (ringChar F)
  exact T.sizes (ringChar F) (multipliers c) (quadratic_size d)

theorem twisted_covered (c : (axes P).Twisted) : Panels.Covered G := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  letI := Gallery.extend_char F K (ringChar F)
  exact T.covered (ringChar F) (multipliers c)

end Data

end QIso.Supplement.TwoLengths
