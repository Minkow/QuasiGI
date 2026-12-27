import Quasigroup.CrossMatrices
import Supplement.RankOneKernel.Image

/-!
# Elementary subgroups in an arbitrary image of SL(3)

The commutator identities are transported through the
homomorphism. No kernel or compatibility of individual
root parameters is specified.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe v
variable {K G : Type v} [Field K] [Group G]

namespace A2
open _root_.Matrix
variable {i j k l : Fin 3}

variable (f : SL(3,K) →* G)

theorem plus (p : i ≠ j) (a b : K) :
    BlockTest.move K p a * BlockTest.move K p b = BlockTest.move K p (a+b) :=
  Subtype.ext (Matrix.transvection_mul_transvection_same i j p a b)

theorem zero (K : Type v) [Field K] (p : i ≠ j) : BlockTest.move K p 0 = 1 := by
  apply Subtype.ext
  simp [BlockTest.move,transvection]

def root (p : i ≠ j) : Subgroup G where
  carrier := Set.range fun t : K => f (BlockTest.move K p t)
  one_mem' := ⟨0,by dsimp only; rw [zero,map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,by dsimp only; rw [←plus,map_mul]⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a,eq_inv_of_mul_eq_one_left (by rw [←map_mul,plus,neg_add_cancel,zero,map_one])⟩

theorem root_mem (p : i ≠ j) (a : K) : f (BlockTest.move K p a) ∈ root f p := ⟨a,rfl⟩

theorem chain (p : i ≠ j) (q : j ≠ k) (r : i ≠ k) :
    ⁅root f p,root f q⁆ = root f r := by
  apply le_antisymm
  · apply commutator_le.mpr
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [←map_commutatorElement,BlockTest.across r]
    exact root_mem _ _ _
  rintro _ ⟨a,rfl⟩
  have e := BlockTest.across r p q a 1
  rw [mul_one] at e
  dsimp only
  rw [←e,map_commutatorElement]
  exact commutator_mem_commutator (root_mem _ p a) (root_mem _ q 1)

theorem idle (p : i ≠ j) (q : k ≠ l) (r : j ≠ k) (t : l ≠ i) :
    ⁅root f p,root f q⁆ = ⊥ := by
  rw [eq_bot_iff,commutator_le]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr
    ((Cross.commute_moves p q r t a b).map f))

end A2

end QIso.Supplement.SimplyLaced
