import Supplement.Ree.Rigidity
import Supplement.RootAction.Pair
import Supplement.Recognition.Fixed

/-!
# Order of the Ree action

The stabilizer computation gives the chart decomposition
without an order hypothesis. In particular the root group
is a Sylow 3-subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

variable [Finite K]

def action : RootAction (group S) (Triple K) Kˣ := S.chart.action (pair S)

theorem orders : RootAction.Orders (Triple K) Kˣ 3 := by
  obtain ⟨n,m,e⟩ := Recognition.field_power (K := K) 3
  constructor
  · exact ⟨n+(n+n),by omega,by rw [Nat.card_prod,Nat.card_prod,e,pow_add,pow_add]⟩
  rw [Nat.card_units]
  have d : 3 ∣ Nat.card K := e.symm ▸ dvd_pow_self 3 m.ne'
  intro t
  apply Nat.prime_three.not_dvd_one
  apply (Nat.dvd_add_right t).mp
  rwa [Nat.sub_add_cancel (Nat.card_pos (α := K))]

theorem order : Nat.card (group S) =
    (Nat.card K^3 + 1) * (Nat.card K^3 * (Nat.card K - 1)) := by
  rw [(action S).order,Nat.card_prod,Nat.card_prod,Nat.card_units,
    show Nat.card K^3 = Nat.card K * (Nat.card K * Nat.card K) by ring]

include S in
theorem large : 27 ≤ Nat.card K := by
  obtain ⟨n,_,b⟩ := Recognition.field_power (K := K) 3
  have a : 3 ≤ n := by
    by_contra! t
    have y := Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ 2 by omega)
    have w := S.size
    omega
  rw [b]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) a

end QIso.Supplement.Ree
