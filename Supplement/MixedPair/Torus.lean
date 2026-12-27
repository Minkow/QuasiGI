import Supplement.MixedPair.Scales

/-!
# Rotation of a diagonal product

Pushing a reflection through a diagonal element contributes the
corresponding coroot evaluated at the inverse multiplier. It
suffices to check that each simple coroot is diagonal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.MixedPair
open Hexagon Subgroup SimplyLaced
universe v
variable {F K G : Type v} [Field F] [Field K] [Group G]

namespace Axes
variable (S : Axes F K G)

structure Stable : Prop where
  first : ∀ a, S.Diagonal (S.A.scale a)
  second : ∀ a, S.Diagonal (S.B.scale a)
  third : ∀ a, S.Diagonal (S.C.scale a)
  last : ∀ a, S.Diagonal (S.D.scale a)

namespace Stable
variable {S} (h : S.Stable) {g : G}
include h

theorem rotate (m : S.Diagonal g) : S.Diagonal (MulAut.conj S.n g) := by
  have a (z : G) (k : S.Diagonal z) : S.Diagonal (MulAut.conj S.A.s z) := by
    obtain ⟨_,_,_,_,w⟩ := k
    rw [w.one.through]
    exact (h.first _).mul w.diagonal
  have b (z : G) (k : S.Diagonal z) : S.Diagonal (MulAut.conj S.B.s z) := by
    obtain ⟨_,_,_,_,w⟩ := k
    rw [w.two.through]
    exact (h.second _).mul w.diagonal
  have c (z : G) (k : S.Diagonal z) : S.Diagonal (MulAut.conj S.C.s z) := by
    obtain ⟨_,_,_,_,w⟩ := k
    rw [w.three.through]
    exact (h.third _).mul w.diagonal
  have d (z : G) (k : S.Diagonal z) : S.Diagonal (MulAut.conj S.D.s z) := by
    obtain ⟨_,_,_,_,w⟩ := k
    rw [w.four.through]
    exact (h.last _).mul w.diagonal
  rw [n,map_mul,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,MulAut.mul_apply]
  exact a _ (b _ (c _ (d _ m)))

theorem criterion {t : G} (r : S.Rotation) {b : Fˣ} {c d : Kˣ}
    (w : S.Labels t 1 b c d) (l : S.Central t) (p : ∃ m : ℕ, t^m = t ∧ S.A.X 1 ^ m = 1)
    (g : ∀ a, a ∈ Submonoid.powers b) (e : c ≠ 1)
    (u : ∀ a, a ∈ Submonoid.powers d) (f : d ≠ 1) :
    ∃ x y : G, closure {x,y} = ⊤ := by
  apply r.regular (t := t)
  refine ⟨?_,transitive w.two g,moves w.three e,transitive w.four u,moves w.four f,
    (l _ (h.rotate w.diagonal)).symm,p⟩
  apply mul_inv_eq_iff_eq_mul.mp
  simpa only [Units.val_one,one_mul] using w.one.pos 1

end Stable
end Axes

end QIso.Supplement.MixedPair
