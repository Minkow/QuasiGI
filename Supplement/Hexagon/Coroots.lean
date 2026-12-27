import Supplement.Hexagon.Cartan
import Supplement.Hexagon.Pair

/-!
# Reading the pinning from two simple reflections

Write the torus in coroot rather than character coordinates.
The second reflection fixes the diagonal whose second character
is one. The first reflection then acts by inversion on the first
character and multiplies the second by the relative norm.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

variable [Algebra F K]

namespace Edge
variable (L : Edge F K)

def first (z : Kˣ × Fˣ) : Kˣ × Fˣ := (L.cross z.2 / z.1,z.2)
def second (z : Kˣ × Fˣ) : Kˣ × Fˣ := (z.1,norm F z.1 / z.2)

theorem rotation {a : Kˣ} {z : Kˣ × Fˣ} (h : L.weights z = (a,1)) :
    L.weights (L.first (second z)) = (a⁻¹,norm F a) := by
  obtain ⟨x,y⟩ := z
  have d : x^2/L.cross y = a := congrArg Prod.fst h
  have e : y^2 = norm F x := div_eq_one.mp (congrArg Prod.snd h)
  have b : second (x,y) = (x,y) := by simp [second,←e,sq]
  rw [b,←d]
  apply Prod.ext
  · change (L.cross y / x)^2/L.cross y = (x^2/L.cross y)⁻¹
    rw [div_pow,div_right_comm,sq (L.cross y),mul_div_cancel_right,inv_div]
  change y^2/norm F (L.cross y/x) = norm F (x^2 / L.cross y)
  rw [map_div,map_div,map_pow,div_div_eq_mul_div,e,sq]

end Edge

structure Coroots (L : Edge F K) (G : Type v) [Group G] where
  left : Axis K G
  right : Axis F G
  t : Kˣ × Fˣ →* G
  left_weight : ∀ a x, MulAut.conj (t a) (left.X x) = left.X ((L.weights a).1 * x)
  right_weight : ∀ a x, MulAut.conj (t a) (right.X x) = right.X ((L.weights a).2 * x)
  left_turn : ∀ z, MulAut.conj (left.reflection (-1)) (t z) = t (L.first z)
  right_turn : ∀ z, MulAut.conj (right.reflection (-1)) (t z) = t (Edge.second z)
  left_opposite : ∀ x, ∃ y, MulAut.conj ((left.reflection (-1)*right.reflection (-1))^3)
    (left.X y) = left.Y x
  right_opposite : ∀ x, ∃ y, MulAut.conj ((left.reflection (-1)*right.reflection (-1))^3)
    (right.X y) = right.Y x
  span : ∀ H : Subgroup G, (∀ x, left.X x ∈ H) → (∀ x, left.Y x ∈ H) →
    (∀ x, right.X x ∈ H) → (∀ x, right.Y x ∈ H) → H = ⊤

namespace Coroots
variable {L : Edge F K} (C : Coroots L G) [Finite K] [Finite F]

def pinning : Pinning K F G where
  left := C.left
  right := C.right
  d := C.t.comp L.coordinates.symm.toMonoidHom
  n := C.left.reflection (-1) * C.right.reflection (-1)
  left_weight a x := by
    change MulAut.conj (C.t (L.coordinates.symm a)) _ = _
    rw [C.left_weight,show L.weights (L.coordinates.symm a) = a from L.coordinates.apply_symm_apply a]
  right_weight a x := by
    change MulAut.conj (C.t (L.coordinates.symm a)) _ = _
    rw [C.right_weight,show L.weights (L.coordinates.symm a) = a from L.coordinates.apply_symm_apply a]
  rotate a := by
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_mul,MulAut.mul_apply,
      C.right_turn,C.left_turn]
    apply congrArg C.t
    apply L.coordinates.injective
    rw [L.coordinates.apply_symm_apply]
    exact L.rotation (L.coordinates.apply_symm_apply (a,1))
  left_opposite := C.left_opposite
  right_opposite := C.right_opposite
  span := C.span

include C in
theorem pinned (size : 2 < Nat.card K) : Pinned G :=
  ⟨K,F,inferInstance,inferInstance,inferInstance,inferInstance,size,⟨C.pinning⟩⟩

end Coroots

theorem split_pair [Finite F] (C : Coroots (Edge.split F) G)
    (h : 2 < Nat.card F) : ∃ g h : G, closure {g,h} = ⊤ :=
  (C.pinned h).pair

theorem cubic_pair [Finite F] [Finite K] {d : Module.finrank F K = 3}
    (C : Coroots (Edge.cubic d) G) : ∃ g h : G, closure {g,h} = ⊤ := by
  apply Pinned.pair
  apply C.pinned
  have q : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [Module.natCard_eq_pow_finrank (K := F),d]
  exact lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_left q _)

end QIso.Supplement.Hexagon
