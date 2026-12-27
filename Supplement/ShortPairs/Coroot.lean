import Supplement.ShortPairs.Direction
import Supplement.RootCone.Long

/-!
# The short coroot on the highest root group

Before the last reflection every factor centralizes the
highest root group. Only the weight on the simple root
at the long end remains to be computed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
open MixedPair

def partialTurn (S : Axes F K G) := S.C.s * (S.D.s * S.B.s)

theorem endWeight {S : Axes F K G} {i : Fˣ → Kˣ} {N : Kˣ → Fˣ}
    (c : S.Cartan i N) (a : Kˣ) :
    Weight S.A (MulAut.conj (partialTurn S) (S.C.scale a)) (N a)⁻¹ := by
  have throughC {g : G} {b : Fˣ} {x y : Kˣ} (w : S.Labels g (N a)⁻¹ b x y) :
      Weight S.A (MulAut.conj S.C.s g) (N a)⁻¹ := by
    rw [w.three.through]
    simpa only [one_mul] using ((c.three x⁻¹).mul w).one
  have throughD {g : G} {b : Fˣ} {x y : Kˣ} (w : S.Labels g (N a)⁻¹ b x y) :
      Weight S.A (MulAut.conj S.C.s (MulAut.conj S.D.s g)) (N a)⁻¹ := by
    rw [w.four.through]
    have e := (c.four y⁻¹).mul w
    simp only [one_mul] at e
    exact throughC e
  rw [partialTurn,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,(c.three a).two.through,inv_inv]
  have e := (c.two (N a)).mul (c.three a)
  simp only [mul_one,one_mul] at e
  exact throughD e

namespace Data
variable {P : Frame F K G} (T : Data P)

theorem partial_silent (a : Kˣ) {g : G} (m : g ∈ T.center) :
    Commute (MulAut.conj (partialTurn (axes P)) ((axes P).C.scale a)) g := by
  have x : Commute (partialTurn (axes P)) g :=
    (T.simple_center (i := C) rfl m).mul_left
      ((T.simple_center (i := D) rfl m).mul_left (T.simple_center (i := B) rfl m))
  exact (x.mul_left (T.scale_center (i := C) rfl a m)).mul_left x.inv_left

theorem scalar_action {i : Fˣ → Kˣ} {N : Kˣ → Fˣ}
    (c : (axes P).Cartan i N) (a : Kˣ) {g : G} (m : g ∈ T.center) :
    MulAut.conj ((direction P).scale a) g = MulAut.conj ((P.axis A).scale (N a)) g := by
  have e : RootSystem.word P path = (axes P).A.s * partialTurn (axes P) := by
    rw [path,RootSystem.cons,RootSystem.cons,RootSystem.cons,RootSystem.cons,RootSystem.empty,mul_one]
    rfl
  change MulAut.conj (MulAut.conj (RootSystem.word P path) ((axes P).C.scale a)) g = _
  rw [e,map_mul,MulAut.mul_apply,(endWeight c a).through,inv_inv,map_mul,MulAut.mul_apply,
    MulAut.conj_apply (MulAut.conj (partialTurn _) _),(T.partial_silent a m).mul_inv_cancel]
  rfl

end Data

end QIso.Supplement.TwoLengths
