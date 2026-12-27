import Supplement.OvoidPanel.Ends
import Supplement.RootStrings.Separation

/-!
# Separating opposite roots in a two-subgroup

Pulling back the second pair gives a subgroup containing the
entire opposite Sylow of the Suzuki group. The affine origin
then rules out all nonidentity positive translations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

namespace Wing
variable (B : Wing S G)
variable [Finite F]

theorem separate {H : Subgroup G} (h : IsPGroup 2 H) (k : B.neg ≤ H) :
    B.pos ⊓ H = ⊥ := by
  let M := H.comap B.j
  have b : IsPGroup 2 M :=
    h.of_injective (B.j.subgroupComap H)
      (fun _ _ e => Subtype.ext (B.faithful (congrArg Subtype.val e)))
  let Q := (Suzuki.action S).other Suzuki.orders
  have j : Q.toSubgroup ≤ M := by
    rw [neg,B.image] at k
    exact Subgroup.map_le_iff_le_comap.mp k
  have t : M = move S.chart.W S.chart.roots := Q.is_maximal' b j
  apply eq_bot_iff.mpr
  rintro x ⟨u,v⟩
  obtain ⟨p,rfl⟩ := B.member u
  have m : S.chart.U p ∈ M := v
  rw [t] at m
  obtain ⟨_,⟨q,rfl⟩,e⟩ := m
  change MulAut.conj S.chart.W (S.chart.U q) = S.chart.U p at e
  have a := congrArg (fun g : S.chart.group => g.val (some 0)) e
  rw [MulAut.conj_apply,swap_inv] at a
  change (S.chart.flip * S.chart.root q * S.chart.flip) (some 0) =
    S.chart.root p (some 0) at a
  simp only [Equiv.Perm.mul_apply,flip_zero,root_top,flip_top,root_apply,
    S.chart.shift_zero,Option.some.injEq] at a
  rw [mem_bot,←a,B.zero]

end Wing

namespace Link
variable (P : Link S G) [Finite F]

theorem separate_pos (i : Bool) {H : Subgroup G}
    (h : IsPGroup 2 H) (k : P.neg i ≤ H) : P.pos i ⊓ H = ⊥ := by
  cases i
  · exact P.B.separate h k
  rw [P.left_neg] at k
  exact P.A.separate 2 h k

theorem pos_power (i : Bool) : IsPGroup 2 (P.pos i) := by
  obtain ⟨n,_,e⟩ := Recognition.field_power (K := F) 2
  cases i
  · exact IsPGroup.of_card (n := n*2) (by rw [P.pos_size,e,pow_mul]; rfl)
  exact IsPGroup.of_card (n := n) (by rw [P.pos_size,e]; rfl)

end Link

end QIso.Supplement.Octagon
