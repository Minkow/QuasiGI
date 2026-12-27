import Supplement.Suzuki.Pair
import Supplement.Suzuki.Axes
import Supplement.RootAction.Pair
import Supplement.Recognition.Fixed

/-!
# The root action and order of the Suzuki group

The pair stabilizer calculation is the only rigidity input to the
order computation. The Sylow argument uses the parity of the
multiplicative group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

variable [Finite K]

theorem pair : S.chart.Pair := by
  apply (pairing S).force
  intro f c n t g
  exact (scales S n t g).rigid

def action : RootAction (group S) (K × K) Kˣ := S.chart.action (pair S)

theorem orders : RootAction.Orders (K × K) Kˣ 2 := by
  obtain ⟨n,m,e⟩ := Recognition.field_power (K := K) 2
  constructor
  · exact ⟨n+n,by omega,by rw [Nat.card_prod,e,pow_add]⟩
  rw [Nat.card_units]
  have d : 2 ∣ Nat.card K := e.symm ▸ dvd_pow_self 2 m.ne'
  intro t
  apply Nat.prime_two.not_dvd_one
  apply (Nat.dvd_add_right t).mp
  rwa [Nat.sub_add_cancel (Nat.card_pos (α := K))]

theorem order : Nat.card (group S) =
    (Nat.card K^2 + 1) * (Nat.card K^2 * (Nat.card K - 1)) := by
  rw [(action S).order,Nat.card_prod,Nat.card_units,sq]

end QIso.Supplement.Suzuki
