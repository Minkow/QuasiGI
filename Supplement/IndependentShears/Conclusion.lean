import Supplement.IndependentShears.Growth
import Supplement.Fusion.Power

/-!
# The degree bound with no extra commutator factor

Taking both terms of the auxiliary pairing to be the entire
abelian group gives weight one. Two independently controlled
labels and the central line then yield a cubic degree bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.IndependentShears
open Subgroup CentralCoordinates QuadraticLabels Amplification Multiplicative
universe u v w

variable {I : Type u} {F G : Type v} [Field F] [Group G]

theorem unit_weight {A J : Type v} [CommGroup A] [Finite A] [Group J]
    (ι : A →* G) (j : J →* A) : Weight ι j 1 := by
  refine ⟨A,inferInstance,inferInstance,ι,⊤,⊤,⟨?_,fun _ _ => mem_top _,?_⟩,?_,
    fun a b => (Commute.all a b).map ι,fun x => ⟨⟨j x,mem_top _⟩,rfl⟩⟩
  · exact fun _ _ => mem_center_iff.mpr (fun _ => mul_comm _ _)
  · exact fun {_} h => (h (mem_top _)).elim
  simp only [Subgroup.card_top,one_pow,mul_one,le_refl]

namespace Family
variable (D : Family I F G) [CharP F 2] [Finite G] [Finite F] [Finite I]

include D

theorem certificate : Model G (Nat.card F ^ (Nat.card I + 1)) := by
  have h := Amplification.field 2 (ι := D.block.includeMap) (j := lift D.L)
    (k := Nat.card F ^ Nat.card I) D.nonzero (unit_weight _ _) (fun _ => D.growth)
  rwa [one_mul,←pow_succ'] at h

theorem power (i : Nat.card I = 2) (b : 8 ≤ Nat.card F)
    (h : Nat.card (MulAut G) ≤ Nat.card F ^ 30) : Fusion.Power G (Nat.card (MulAut G)) := by
  have t := D.certificate
  rw [i] at t
  exact Fusion.power_of_labels (e := 9) t (by omega) (by decide) (by decide)
    (Nat.pow_le_pow_left b 3) (by decide) h

end Family

end QIso.Supplement.IndependentShears
