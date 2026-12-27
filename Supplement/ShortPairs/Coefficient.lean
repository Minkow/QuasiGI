import Supplement.ShortPairs.Coroot
import Supplement.ShortPairs.Scalar

/-!
# The two choices of quadratic coefficient

Only the value at zero and agreement with the unit
character are needed to read the last component.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Multiplicative
open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]

structure Coefficient (P : Frame F K G) (n : K → F) where
  i : Fˣ → Kˣ
  N : Kˣ → Fˣ
  cartan : (axes P).Cartan i N
  zero : n 0 = 0
  unit : ∀ a : Kˣ, n a = N a

namespace Coefficient
variable {P : Frame F K G} {n : K → F}

def split {S : Frame F F G} (s : Split S) : Coefficient S (fun x => x^2) :=
  ⟨id,fun a => a^2,s.all,by simp,fun a => by rw [Units.val_pow_eq_pow_val]⟩

def twisted [Finite K] [Algebra F K] (s : (axes P).Twisted) :
    Coefficient P (Algebra.norm F) :=
  ⟨Units.map (algebraMap F K).toMonoidHom,Hexagon.norm F,s,by
    letI : FiniteDimensional F K := Module.Finite.of_finite
    exact Algebra.norm_zero ..,fun _ => rfl⟩

theorem weights (c : Coefficient P n) : Multipliers P := multipliers c.cartan
end Coefficient

namespace Data.Family
variable {P : Frame F K G} {T : Data P} (r : T.Family)

theorem mem (x : F) : r.line (ofAdd x) ∈ T.center := r.full.le ⟨_,rfl⟩

def d (x : F) := MulAut.conj (direction P).s⁻¹ (r.line (ofAdd x))

theorem d_mem (x : F) : r.d x ∈ T.U (V.e B) := by
  have e : move (direction P).s⁻¹ T.center = T.U (V.e B) := by rw [←T.direction_up,move_inv]
  exact e.le (move_intro _ (r.mem x))

theorem turn {n : K → F} (c : Coefficient P n) (a : Kˣ) (x : F) :
    MulAut.conj (Pin.turn (direction P) a) (r.d x) = r.line (ofAdd (n a * x)) := by
  rw [d,Pin.turn,←MulAut.mul_apply,←map_mul,mul_inv_cancel_right,T.scalar_action c.cartan a (r.mem x),
    r.scale,c.unit]

end Data.Family

end QIso.Supplement.TwoLengths
