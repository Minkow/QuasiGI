import Supplement.BinaryStrings.Zero

/-!
# The character of the first short direction

Pull a diagonal element back through the four reflections.
The simple short multiplier in the resulting four labels
is the character with exponents (1,1,2,1).
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
open MixedPair
theorem through_turn {R : Axis F G} {g : G} {a : Fˣ} (w : Weight R g a) (t : Fˣ) (z : G) :
    MulAut.conj g (MulAut.conj (Pin.turn R t) z) =
      MulAut.conj (Pin.turn R t) (MulAut.conj (R.scale a⁻¹ * g) z) := by
  have h : g * Pin.turn R t = Pin.turn R (a*t) * g :=
    mul_inv_eq_iff_eq_mul.mp (w.image t)
  have j : Pin.turn R (a*t) = Pin.turn R t * R.scale a⁻¹ := by
    rw [Pin.reverse,Pin.reverse,mul_inv_rev,Weight.scale_mul,mul_assoc]
  rw [←MulAut.mul_apply,←MulAut.mul_apply,←map_mul,←map_mul,h,j,mul_assoc]

theorem through_step {R : Axis F G} {g : G} {a : Fˣ} (w : Weight R g a) (z : G) :
    MulAut.conj g (MulAut.conj R.s z) =
      MulAut.conj R.s (MulAut.conj (R.scale a⁻¹ * g) z) := by
  simpa only [Pin.turn_one] using through_turn w 1 z

theorem entry_weight {S : Axes F F G} (s : S.Split) {g : G} {a b c d : Fˣ}
    (h : S.Labels g a b c d) (x : F) :
    MulAut.conj g (MulAut.conj S.A.s (MulAut.conj S.C.s
      (MulAut.conj S.D.s (MulAut.conj S.B.s (S.C.X x))))) =
    MulAut.conj S.A.s (MulAut.conj S.C.s (MulAut.conj S.D.s
      (MulAut.conj S.B.s (S.C.X (↑(c^2 * (a*b) * d) * x))))) := by
  have u := (s.one a⁻¹).mul h
  simp only [inv_inv,one_mul] at u
  have v := (s.three c⁻¹).mul u
  simp only [inv_inv,inv_pow,one_mul] at v
  have t := (s.four (c*d)⁻¹).mul v
  simp only [inv_inv,one_mul] at t
  have m := (s.two (c^2*(a*b))⁻¹).mul t
  rw [through_step h.one,through_step u.three,through_step v.four,through_step t.two,m.three.pos]
  have f : c*d*((c^2)⁻¹*c) = d := by
    rw [pow_two,mul_inv_rev,mul_assoc c⁻¹,inv_mul_cancel,mul_one,mul_comm c d,mul_inv_cancel_right]
  simp only [id_eq,inv_inv,f]

theorem low_weight (s : Split P) {g : G} {a b c d : Fˣ}
    (h : (axes P).Labels g a b c d) (x : F) :
    MulAut.conj g ((direction P).X x) = (direction P).X (↑(c^2 * (a*b) * d) * x) := by
  have e (u : F) : (direction P).X u =
      MulAut.conj (RootSystem.word P path) ((axes P).C.X u) := rfl
  simp only [e,path,RootSystem.cons,RootSystem.empty,mul_one,map_mul,MulAut.mul_apply]
  exact entry_weight s.all h x

end QIso.Supplement.TwoLengths
