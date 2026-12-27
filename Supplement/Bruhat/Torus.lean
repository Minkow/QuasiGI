import Supplement.Bruhat.Scalar
import Supplement.Chamber.Sylow

/-!
# A faithful diagonal representation

Recording one multiplier per simple root embeds the diagonal
subgroup in a product of unit groups. In particular its order is
prime to the field characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] [Finite K] {D} (C : D.roots.Cartan) (S : Shape P)
include C S

theorem characters : ∃ f : D.torus →* (I → Kˣ), ∀ g i, f g i = D.coeff g i := by
  refine ⟨{ toFun := D.coeff
            map_one' := ?_
            map_mul' := ?_ },fun _ _ => rfl⟩
  · funext i
    apply Units.ext
    apply (D.R i).inj
    rw [←D.at_one,Subgroup.coe_one,map_one]
    rfl
  intro g h
  funext i
  apply Units.ext
  apply (D.R i).inj
  rw [←D.at_one,Subgroup.coe_mul,map_mul,MulAut.mul_apply,D.at_one,scalar C S,
    Pi.mul_apply,Units.val_mul]

variable [IsSimpleGroup G]

theorem divides : Nat.card D.torus ∣ Nat.card Kˣ ^ Nat.card I := by
  obtain ⟨f,k⟩ := characters C S
  have h : Function.Injective f := by
    intro g t e
    apply Subtype.ext
    apply D.determined S.i (D.torus_neg g) (D.torus_neg t)
    intro i a
    rw [scalar C S,scalar C S,←k,←k,e]
  have m := f.range.card_subgroup_dvd_card
  rw [Nat.card_fun] at m
  rw [Nat.card_congr (Equiv.ofInjective f h)]
  exact m

theorem torus_bound : Nat.card D.torus ≤ Nat.card K ^ Nat.card I := by
  have k := Nat.le_of_dvd (pow_pos (Nat.card_pos (α := Kˣ)) _) (divides C S)
  rw [Nat.card_units] at k
  exact k.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem torus_prime (p : ℕ) [CharP K p] : p.Coprime (Nat.card D.torus) :=
  ((Gallery.field_units K p).pow_right _).of_dvd_right (divides C S)

end LocalData

end QIso.Supplement.SimplyLaced
