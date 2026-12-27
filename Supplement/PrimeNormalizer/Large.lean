import Supplement.PrimeNormalizer.Divisor
import Supplement.PrimeNormalizer.Orbit

/-!
# A prime group acts freely off its fixed points
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {p : ℕ} [Fact p.Prime]

theorem free_orbit {H : Subgroup G} (s : Nat.card H = p) {x : X} (m : x ∉ Fix H X) :
    Nat.card (orbit H x) = p := by
  letI : Finite H := Nat.finite_of_card_ne_zero (by rw [s]; exact (Fact.out : p.Prime).ne_zero)
  have d := orbit_order H x
  rw [s] at d
  have h := (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (dvd_of_mul_right_eq _ d)
  refine h.resolve_left fun e => ?_
  have a : Subsingleton (orbit H x) := (Nat.card_eq_one_iff_unique.mp e).1
  exact m fun g => congrArg Subtype.val (a.elim (⟨g • x,g,rfl⟩ : orbit H x)
    ⟨x,mem_orbit_self x⟩)

end QIso.Supplement.Witt
