import Supplement.OctagonWeights.Reflection
import Supplement.RootIntervals.Cut

/-!
# Torus invariance of the intervening bands

Only the first three nontrivial target factors enter the
elimination argument. Keep the action on the middle Suzuki
group in both coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Suzuki.Twist F} {P : Link S G}

namespace Weights
variable {g : G} {a b : Fˣ} (m : Weights P g a b)
include m
variable [Finite F]

theorem on_band (D : P.Arc) {j k : ℕ} (l : 2 ≤ j) (r : k ≤ 5) :
    ∀ x ∈ P.band true j k, MulAut.conj g x ∈ P.band true j k := by
  suffices h : P.band true j k ≤ (P.band true j k).comap (MulAut.conj g).toMonoidHom from
    fun _ a => h a
  apply P.band_le
  intro i p q x w
  apply P.in_band p q
  change x ∈ P.R i at w
  change MulAut.conj g x ∈ P.R i
  have d : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases d with rfl|rfl|rfl
  · rw [←P.pos2] at w ⊢
    obtain ⟨t,rfl⟩ := P.A2.member w
    rw [m.left_line]
    exact P.A2.mem _
  · rw [←P.pos3] at w ⊢
    obtain ⟨t,rfl⟩ := P.B3.member w
    rw [m.middle_wing]
    exact P.B3.mem _
  rw [←D.pos4] at w ⊢
  obtain ⟨t,rfl⟩ := P.A4.member w
  rw [m.middle_line]
  exact P.A4.mem _

end Weights

end QIso.Supplement.Octagon
