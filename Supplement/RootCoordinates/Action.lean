import Supplement.RootCoordinates.Scalars

/-!
# All six scalars from the two simple-root characters

Write x and y for the simple-root scalars. The weights of
B, C, Z, D, E, A in order are y, xι(y), N(x)y²,
ι(N(x)y)/x, N(x)y and x, with ι the field inclusion.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}

structure Weights (P : Coordinates K F G) (x : Kˣ) (y : Fˣ) (g : G) : Prop where
  a : ∀ t, MulAut.conj g (P.A t) = P.A (x*t)
  b : ∀ t, MulAut.conj g (P.B t) = P.B (y*t)
  c : ∀ t, MulAut.conj g (P.C t) = P.C (↑(x * P.lift y)*t)
  d : ∀ t, MulAut.conj g (P.D t) = P.D (↑(P.lift (P.down x*y)/x)*t)
  e : ∀ t, MulAut.conj g (P.E t) = P.E (↑(P.down x*y)*t)
  z : ∀ t, MulAut.conj g (P.Z t) = P.Z (↑(P.down x*y^2)*t)

namespace Apartment
variable (S : Apartment P)
include S

theorem action (x : Kˣ) (y : Fˣ) : ∃ g, Weights P x y g := by
  obtain ⟨a,b,r,s⟩ := S.independent x y
  subst x y
  have h : P.down (a^2/P.lift b) * (b^2/P.down a) = P.down a / b := by
    rw [map_div,map_pow,P.cube,div_mul_div_comm,
      pow_succ (P.down a) 1,pow_one,pow_succ b 2]
    simp only [div_eq_div_iff_mul_eq_mul]
    ac_rfl
  have v : P.down (a^2/P.lift b) * (b^2/P.down a)^2 = b := by
    rw [sq (b^2/P.down a),←mul_assoc,h,div_mul_div_comm]
    rw [div_eq_iff_eq_mul,sq]
    ac_rfl
  have k : (a^2/P.lift b) * P.lift (b^2/P.down a) = a^2/P.lift (P.down a/b) := by
    rw [map_div,map_pow,div_mul_div_comm,map_div,div_div_eq_mul_div,div_eq_div_iff_mul_eq_mul,sq (P.lift b)]
    ac_rfl
  have l : P.lift (P.down (a^2/P.lift b) * (b^2/P.down a)) / (a^2/P.lift b) =
      P.lift (P.down a)/a^2 := by
    rw [h,map_div,div_div_div_cancel_right]
  refine ⟨P.t a b,P.short_weight a b,P.long_weight a b,?_,?_,?_,?_⟩
  · rw [k]
    exact P.C_weight a b
  · rw [l]
    exact P.D_weight a b
  · rw [h]
    exact P.E_weight a b
  rw [v]
  exact P.Z_weight a b

end Apartment

end QIso.Supplement.Hexagon
