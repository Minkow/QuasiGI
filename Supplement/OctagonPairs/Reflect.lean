import Supplement.OctagonPairs.Normal

/-!
# Reflecting one pairing to obtain two independent shears

The right reflection interchanges the two commuting rows and
fixes the output line pointwise. No condition between the two
conjugating elements is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

structure Rows (P : Link S G) (X : F → G) (Y U : Line F G) : Prop where
  exchange : ∀ u, MulAut.conj P.B.s (U.X u) = Y.X u
  joint : ∀ u v, Commute (U.X u) (Y.X v)
  middle : ∀ u v, Commute (P.B3.C.X u) (Y.X v)
  fixed : ∀ u v, Commute (X u) (P.B3.C.X v)
  other : ∀ u v, Commute (X u) (U.X v)
  scale : ∀ {a : Fˣ} {g : G}, Weights P g a 1 → ∀ t,
    MulAut.conj g (Y.X t) = Y.X (↑(rho S a)*t) ∧
    MulAut.conj g (U.X t) = U.X (↑(rho S a)*t)

namespace Rows
variable {X : F → G} {Y U : Line F G} (R : Rows P X Y U)
include R

theorem back (u : F) : MulAut.conj P.B.s (Y.X u) = U.X u := by
  rw [←R.exchange,←MulAut.mul_apply,←map_mul,P.B.involution,map_one,MulAut.one_apply]

theorem double [Finite F] (D : P.Arc) {p q w : F} (n : w ≠ 0)
    (e : ∀ t u, ⁅X (t*p),Y.X (u*q)⁆ = P.B3.C.X (t*u*w)) :
    Nonempty (IndependentShears.Family Bool F G) := by
  let y (i : Bool) := resize (if i then U else Y) q
  let x (i : Bool) (t : F) := if i then MulAut.conj P.B.s (X (t*p)) else X (t*p)
  refine ⟨⟨resize P.B3.C w,y,x,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [at_resize,one_mul]
    exact fun h => n (P.B3.C.faithful (h.trans P.B3.C.zero.symm))
  · rintro t (_|_) u
    · exact R.middle _ _
    have d := (R.middle (t*w) (u*q)).map (MulAut.conj P.B.s)
    rw [D.fixed,R.back] at d
    exact d
  · rintro (_|_) t (_|_) u
    · exact Y.commute _ _
    · exact (R.joint _ _).symm
    · exact R.joint _ _
    exact U.commute _ _
  · rintro (_|_) t u
    · exact R.fixed _ _
    have d := (R.fixed (t*p) (u*w)).map (MulAut.conj P.B.s)
    rw [D.fixed] at d
    exact d
  · rintro (_|_) t (_|_) h u
    · exact (h rfl).elim
    · exact R.other _ _
    · have d := (R.other (t*p) (u*q)).map (MulAut.conj P.B.s)
      rw [R.exchange] at d
      exact d
    exact (h rfl).elim
  · rintro (_|_) t u
    · exact e t u
    have d := congrArg (MulAut.conj P.B.s) (e t u)
    rw [map_commutatorElement,R.back,D.fixed] at d
    exact d
  intro b
  obtain ⟨a,rfl⟩ := delta_onto (S := S) b
  obtain ⟨g,h⟩ := P.characters a 1
  refine ⟨g,fun t => ?_,?_⟩
  · rw [at_resize,h.c3,map_one,map_one,mul_one,at_resize,mul_assoc]
  rintro (_|_) t
  · refine ⟨↑(rho S a)*t,?_⟩
    change MulAut.conj g (Y.X (t*q)) = Y.X (↑(rho S a)*t*q)
    rw [(R.scale h _).1,mul_assoc]
  refine ⟨↑(rho S a)*t,?_⟩
  change MulAut.conj g (U.X (t*q)) = U.X (↑(rho S a)*t*q)
  rw [(R.scale h _).2,mul_assoc]

end Rows

end QIso.Supplement.Octagon
