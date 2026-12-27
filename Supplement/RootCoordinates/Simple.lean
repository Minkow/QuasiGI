import Supplement.Hexagon.Coroots

/-!
# The short and long simple roots in a common orientation

Use α for the short root and β for the long one. The two
parameter maps are inclusion and norm in the cubic case. In
the split case they are the identity and cubing.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

structure Coordinates (K F G : Type v) [Field K] [Field F] [Group G] where
  short : Axis K G
  long : Axis F G
  lift : Fˣ →* Kˣ
  down : Kˣ →* Fˣ
  cube : ∀ a, down (lift a) = a^3
  t : Kˣ → Fˣ → G
  short_weight : ∀ a b x, MulAut.conj (t a b) (short.X x) =
    short.X (↑(a^2/lift b)*x)
  long_weight : ∀ a b x, MulAut.conj (t a b) (long.X x) =
    long.X (↑(b^2/down a)*x)
  first : ∀ a b, MulAut.conj (short.reflection (-1)) (t a b) = t (lift b/a) b
  second : ∀ a b, MulAut.conj (long.reflection (-1)) (t a b) = t a (down a/b)

namespace Coordinates

theorem norm_self (b : Fˣ) : norm F b = b := by
  apply Units.ext
  change Algebra.norm F (b : F) = (b : F)
  simp [Algebra.norm_self]

def split (C : Coroots (Edge.split F) G) : Coordinates F F G where
  short := C.right
  long := C.left
  lift := MonoidHom.id _
  down := powMonoidHom 3
  cube _ := rfl
  t a b := C.t (b,a)
  short_weight a b x := by rw [C.right_weight]; simp [Edge.weights,norm_self]
  long_weight a b x := C.left_weight (b,a) x
  first a b := by rw [C.right_turn]; simp [Edge.second,norm_self]
  second a b := C.left_turn (b,a)

def triality [Algebra F K] {h : Module.finrank F K = 3} (C : Coroots (Edge.cubic h) G) :
    Coordinates K F G where
  short := C.left
  long := C.right
  lift := (Edge.cubic h).cross
  down := norm F
  cube := (Edge.cubic h).cube
  t a b := C.t (a,b)
  short_weight a b x := C.left_weight (a,b) x
  long_weight a b x := C.right_weight (a,b) x
  first a b := C.left_turn (a,b)
  second a b := C.right_turn (a,b)

end Coordinates

end QIso.Supplement.Hexagon
