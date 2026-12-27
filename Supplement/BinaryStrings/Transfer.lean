import Supplement.BinaryStrings.Linear
import Supplement.BinaryStrings.Commutation

/-!
# One elementary transfer

Check the two moving entries, the two endpoints of
the strings, the two orthogonal entries and the central
line separately.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem transfer (t : F) : (r.coords s).Transfer .last .middle t ((axes P).C.X t) := by
  have u := (P.axis C).X_mem t
  have v := T.axes_silent (i := C) rfl
  constructor
  · intro x
    exact (StringLaw.quiet v.1 (r.mem x) u).symm.mul_inv_cancel
  · intro x
    rw [Pin.subtract,r.linear_y]
    exact r.coordinates_commute s _ ((r.coords s).y_mem _ _) _ ((r.coords s).y_mem _ _)
  · intro x
    rw [Pin.subtract,r.linear_x]
    exact r.coordinates_commute s _ ((r.coords s).x_mem _ _) _ ((r.coords s).x_mem _ _)
  · intro i n x
    cases i
    · exact (n rfl).elim
    · exact (StringLaw.quiet (T.upper_string s).last (r.y_mem s .middle x) u).symm.mul_inv_cancel
    exact (StringLaw.quiet (T.C_first_high s) ((T.pos C).ge u) (r.y_mem s .first x)).mul_inv_cancel
  intro i n x
  cases i
  · exact (StringLaw.quiet (T.lower_string s).last (r.x_mem s .last x) u).symm.mul_inv_cancel
  · exact (n rfl).elim
  exact (StringLaw.quiet (T.C_first_low s) ((T.pos C).ge u) (r.x_mem s .first x)).mul_inv_cancel

end Data.Family

end QIso.Supplement.TwoLengths
