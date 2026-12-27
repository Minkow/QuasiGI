import Supplement.OrbitCost.Sizes
import Supplement.PairedForms.Mixed

/-!
# Three costs at relative rank four

With 24 positive parameters and four simple parameters the
automorphism bound has exponent 80. With 36 and six the exponent
is 120. Each comparison below uses a different degree argument.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels.Chambers
open Subgroup Equiv Hexagon
universe u v w t
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G} {p : ℕ} {D : Chambers P p}

open Fusion PairedForms Multiplicative
variable [Fintype I] [Finite G] [Fact p.Prime] {F : Type v} [Field F] [Finite F]
  {B : Type w} {C : Type t} [Finite B] {L : Multiplicative F →* G}

namespace Sizes

theorem odd [Finite C] (M : D.Sizes (Nat.card F) 24 4)
    (A : Pairs B L) (E : Blocks C F L) (b : A.toBlocks.Apart E)
    (r : PairedForms.Transitive L) (l : 7 ≤ Nat.card B + Nat.card C) (k : (2 : F) ≠ 0)
    (h : ∀ i t s, ⁅E.x i t,E.y i s⁆ = L (ofAdd (2*t*s))) :
    Power G (Nat.card (MulAut G)) := by
  have z : (-1 : Fˣ) ≠ 1 := by
    intro e
    have n : (-1 : F) = 1 := congrArg Units.val e
    exact k (by rw [←one_add_one_eq_two,←eq_neg_iff_add_eq_zero,n])
  letI : Nontrivial Fˣ := ⟨-1,1,z⟩
  have q : 1 < Nat.card Fˣ := Finite.one_lt_card
  rw [Nat.card_units] at q
  exact A.scalar E b r l (by omega) k h (M.count.trans
    (Nat.pow_le_pow_right Nat.card_pos (by decide)))

theorem even [CharP F 2] (M : D.Sizes (Nat.card F) 24 4)
    {E : CentralCoordinates.Array C F G} (A : Pairs B E.z) (m : E.Moves) (b : E.Abelian)
    (n : E.z (ofAdd 1) ≠ 1) (l : 4 ≤ Nat.card B) (s : 3 ≤ Nat.card C)
    (u : ∀ i t, ∀ z ∈ E.entries, Commute (A.x i t) z)
    (v : ∀ i t, ∀ z ∈ E.entries, Commute (A.y i t) z) :
    Power G (Nat.card (MulAut G)) :=
  power_of_labels (Binary.model A m b n l s u v) Nat.card_pos (e := 9)
    (by decide) (by decide) (Nat.pow_le_pow_left Finite.one_lt_card _) (by decide) M.count

theorem twisted [Finite C] (M : D.Sizes (Nat.card F) 36 6)
    {E : Type v} [Field E] [Algebra F E] [Finite E] (d : Module.finrank F E = 2)
    (A : Pairs B L) (S : Blocks C E L) (b : A.toBlocks.Apart S)
    (r : PairedForms.Transitive L) (l : 10 ≤ Nat.card B + Nat.card C * 2)
    (h : ∀ i x y a, x*y^Nat.card F + x^Nat.card F*y = algebraMap F E a →
      ⁅S.x i x,S.y i y⁆ = L (ofAdd a)) :
    Power G (Nat.card (MulAut G)) :=
  A.quadratic d S b r l h (M.count.trans (Nat.pow_le_pow_right Nat.card_pos (by decide)))

end Sizes

end QIso.Supplement.Panels.Chambers
