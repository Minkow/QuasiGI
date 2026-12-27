import Supplement.Hexagon.RankOne
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A rank-two pinning with a sixth-turn

Use a first simple root over K and a second simple root over F.
Write torus coordinates as the two simple-root characters.
Only the restriction of the rotation to the first torus factor
is needed. Its cube takes each simple root group onto the
opposite one. No presentation of the automorphism group is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

variable [Algebra F K]

def norm (F : Type v) [Field F] [Algebra F K] : Kˣ →* Fˣ :=
  Units.map (Algebra.norm F)

structure Pinning (K F G : Type v) [Field K] [Field F] [Algebra F K] [Group G] where
  left : Axis K G
  right : Axis F G
  d : Kˣ × Fˣ →* G
  n : G
  left_weight : ∀ a x, MulAut.conj (d a) (left.X x) = left.X (a.1 * x)
  right_weight : ∀ a x, MulAut.conj (d a) (right.X x) = right.X (a.2 * x)
  rotate : ∀ a : Kˣ, MulAut.conj n (d (a,1)) = d (a⁻¹,norm F a)
  left_opposite : ∀ x, ∃ y, MulAut.conj (n^3) (left.X y) = left.Y x
  right_opposite : ∀ x, ∃ y, MulAut.conj (n^3) (right.X y) = right.Y x
  span : ∀ H : Subgroup G, (∀ x, left.X x ∈ H) → (∀ x, left.Y x ∈ H) →
    (∀ x, right.X x ∈ H) → (∀ x, right.Y x ∈ H) → H = ⊤

namespace Pinning
variable (P : Pinning K F G)

theorem faithful : Function.Injective P.d := by
  intro a b e
  apply Prod.ext
  · have h := P.left_weight a 1
    rw [e,P.left_weight,mul_one,mul_one] at h
    exact Units.ext (P.left.inj h.symm)
  have h := P.right_weight a 1
  rw [e,P.right_weight,mul_one,mul_one] at h
  exact Units.ext (P.right.inj h.symm)

theorem generate {H : Subgroup G} (x : ∀ a, P.left.X a ∈ H)
    (y : ∀ a, P.right.X a ∈ H) (w : P.n ∈ H) : H = ⊤ := by
  have m := H.pow_mem w 3
  refine P.span H x ?_ y ?_
  · intro a
    obtain ⟨b,e⟩ := P.left_opposite a
    rw [←e,MulAut.conj_apply]
    exact H.mul_mem (H.mul_mem m (x b)) (H.inv_mem m)
  intro a
  obtain ⟨b,e⟩ := P.right_opposite a
  rw [←e,MulAut.conj_apply]
  exact H.mul_mem (H.mul_mem m (y b)) (H.inv_mem m)

end Pinning

end QIso.Supplement.Hexagon
