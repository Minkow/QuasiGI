import Supplement.LongCycle.Recover
import Supplement.OctadAction.Multiplier

/-!
# Orders for the five- and four-transitive designs

The normalizer calculation applies in both degrees. The group
order and the tuple stabilizer order are not design hypotheses.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable [Finite X] [Finite G] [FaithfulSMul G X]

theorem Preserves.five {S : Octads X 2} (d : Preserves G S)
    (t : IsMultiplyPretransitive G X 5) (v : EvenAction G X) : Action G X := by
  obtain ⟨m,k,_,h⟩ := d.multiplier t
  have e : m * Nat.card G = 23 * 21288960 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 19)
    exact k.trans (by decide)
  have s : Nat.card X = 24 := S.size
  let P : Sylow 23 G := Classical.choice inferInstance
  have a := (recover s.le v (by decide) (h (by decide)) e P).1
  rw [a] at e
  exact ⟨Or.inr ⟨s,by omega⟩,by rw [s]; exact t⟩

theorem Preserves.four {S : Octads X 1} (d : Preserves G S)
    (t : IsMultiplyPretransitive G X 4) (v : EvenAction G X) : Action G X := by
  obtain ⟨m,k,_,h⟩ := d.multiplier t
  have e : m * Nat.card G = 23 * 887040 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 19)
    exact k.trans (by decide)
  have s : Nat.card X = 23 := S.size
  let P : Sylow 23 G := Classical.choice inferInstance
  obtain ⟨a,_⟩ := recover (by omega : Nat.card X ≤ 24) v (by decide) (h (by decide)) e P
  rw [a] at e
  exact ⟨Or.inl ⟨s,by omega⟩,by rw [s]; exact t⟩

end QIso.Supplement.Witt
