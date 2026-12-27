import Supplement.OctagonPairs.Split

/-!
# From a fixed nonzero coordinate to a commuting pair

Taking the right torus coordinate equal to one scales the two
linear groups by the same arbitrary unit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki Multiplicative
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Link.Intervals
variable (D : P.Intervals)
include D
variable [Finite F] [Finite G]

omit D [Finite G] in
theorem spread {u : F} (n : u ≠ 0)
    (m : ∀ x ∈ P.A2.pos, Commute x (P.A4.X u)) (s t : F) :
    Commute (P.A2.X s) (P.A4.X t) := by
  by_cases q : t = 0
  · simp [q]
  let c := Units.mk0 (t/u) (div_ne_zero q n)
  obtain ⟨a,e⟩ := rho_onto S c
  obtain ⟨g,h⟩ := P.characters a 1
  have v := (m _ (P.A2.mem (s/c.val))).map (MulAut.conj g)
  rw [h.left_line,h.middle_line,e,map_one,map_one,one_pow,mul_one,
    mul_div_cancel₀ s c.ne_zero,show (c:F)*u = t from div_mul_cancel₀ _ n] at v
  exact v

theorem alternate (h : ¬ P.Quiet) :
    (∃ p : F × F, ∃ u, ¬ Commute (P.B1.X p) (P.A4.X u)) ∧
    ∀ s t, Commute (P.A2.X s) (P.A4.X t) := by
  obtain ⟨p,u,n,m⟩ := D.forces h
  have z : u ≠ 0 := by
    intro k
    rw [k,Line.zero] at n
    exact n (Commute.one_right _)
  exact ⟨⟨p,u,n⟩,spread z m⟩

end Link.Intervals

end QIso.Supplement.Octagon
