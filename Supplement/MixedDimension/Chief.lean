import Supplement.TableWeight.Soluble
import Quasigroup.ChiefBudget

/-!
# A fourth-power price for each soluble chief factor
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Soluble Soluble.Linear Subgroup Factors
universe v
variable {Q : Type v} [Group Q] {R A : Subgroup Q}

def Quartic (R : Subgroup Q) : Prop := (cent R).index ≤ Nat.card R^4

theorem Quartic.initial (Q : Type v) [Group Q] : Quartic (⊥ : Subgroup Q) := by
  have h : cent (⊥ : Subgroup Q) = ⊤ := by
    apply top_unique
    intro g _
    exact mem_centralizer_iff.mpr fun y m => by rw [mem_bot.mp m,one_mul,mul_one]
  simp [Quartic,h]

variable [Finite Q] [IsSolvable Q]

theorem chief_price (c : Socle.Atom A) : Quartic A := by
  obtain ⟨_,e⟩ := atomElementary c
  letI := c.normal
  haveI : IsSolvable (Soluble.conjugate A).range :=
    solvable_of_surjective (Soluble.conjugate A).rangeRestrict_surjective
  haveI : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr c.nonzero
  have j : Chief A := ⟨c.nonzero,c.minimal⟩
  have ker : (Soluble.conjugate A).ker ≤ cent A := by
    intro x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    have z : x*y*x⁻¹ = y :=
      congrArg (fun t : MulAut A => (t ⟨y,hy⟩).val) (MonoidHom.mem_ker.mp hx)
    exact (mul_inv_eq_iff_eq_mul.mp z).symm
  have t := index_antitone ker
  rw [index_ker] at t
  exact t.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (TableWeight.soluble_four e j.irreducible))

theorem Quartic.add (pay : Quartic R) (n : R.Normal)
    (c : Socle.Atom A) (fresh : ¬ A ≤ R) : Quartic (R ⊔ A) := by
  have d := order_product (c.disjoint n fresh)
  unfold Quartic
  rw [cent_sup]
  refine index_inf_le.trans ?_
  refine (Nat.mul_le_mul pay (chief_price c)).trans ?_
  rw [←mul_pow,mul_comm,sup_comm]
  exact Nat.pow_le_pow_left d _

end QIso.Supplement.MixedDimension
