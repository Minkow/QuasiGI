import Supplement.Hexagon.RankOne

/-!
# Conjugation between opposite root groups on a single axis

For t nonzero the word X(t) Y(-1/t) X(t) carries X(t²a) to
Y(-a). Conversely a word X(t) Y(s) X(t) interchanging even one
nontrivial pair of elements forces ts = -1.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Axis
variable (R : Axis K G)

def word (t s : K) := R.X t * R.Y s * R.X t

theorem exchange {t : K} (n : t ≠ 0) (a : K) :
    R.word t (-t⁻¹) * R.X (t^2*a) = R.Y (-a) * R.word t (-t⁻¹) := by
  unfold word X Y
  simp only [←map_mul]
  apply congrArg R.j
  apply Subtype.ext
  simp [upper,lower]
  field_simp
  ring_nf
  simp

theorem parameter {t s u v : K} (p : u ≠ 0)
    (e : R.word t s * R.X u = R.Y v * R.word t s) : t*s = -1 := by
  unfold word X Y at e
  simp only [←map_mul] at e
  have h := congrArg (fun g : SL(2,K) => g.val 0 1) (R.faithful e)
  simp [upper,lower] at h
  exact eq_neg_of_add_eq_zero_right (h.resolve_right p)

theorem transfer {t s u v : K} (p : t*s = -1)
    (e : R.word t s * R.X u = R.Y v * R.word t s) : u = -(t^2*v) := by
  unfold word X Y at e
  simp only [←map_mul] at e
  have h := congrArg (fun g : SL(2,K) => g.val 1 1) (R.faithful e)
  simp [upper,lower] at h
  linear_combination (u - t^2*v)*p - t*h

end Axis
end QIso.Supplement.Hexagon
