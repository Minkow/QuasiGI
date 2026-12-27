import Supplement.OrbitLabels.Numbering
import Supplement.OrbitLabels.Detection
import Quasigroup.FibreActionBound
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The original display already pays for all positions

A product of r nontrivial simple groups has order at least 2^r.
The width invariant consequently reserves at least r+1 copies
of the auxiliary set, also when there are no simple positions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OrbitLabels
open Subgroup Equiv Consistency Glue Glue.Active
universe u
open FibreAction
variable {I G H : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
  {π : H →* G}

variable {D : Extension T π} {B : Board H} [Fintype I] [∀ i, IsSimpleGroup (T i)]
  [∀ i, Finite (T i)] {y : I → B.X} {m : ℕ}

/-- Reserve the same number of places at each position. Extend
the action by the identity on every unused place. -/
def packed (na : ∀ i, Diagonal.Nonabelian (T i)) (read : Sees D B y)
    (room : B.degree ≤ m) : FibreNode.Route D na (I × Fin m) where
  move := (Perm.viaEmbeddingHom (pack D B room)).comp (action D B na)
  root i := pack D B room (mark D B i (y i))
  same i a b := by
    rw [detects na read,MonoidHom.comp_apply,MonoidHom.comp_apply,Perm.viaEmbeddingHom_apply,
      Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply,Perm.viaEmbedding_apply,
      (pack D B room).injective.eq_iff]
  owner := Prod.fst
  land i g := by
    change ((action D B na g).viaEmbedding (pack D B room)
      (pack D B room (mark D B i (y i)))).1 = _
    rw [Perm.viaEmbedding_apply]
    rfl

def positions (I : Type u) [Fintype I] (M : ℕ) := M / (Fintype.card I + 1)

abbrev Slots (I : Type u) [Fintype I] (M : ℕ) := I × Fin (positions I M)

theorem places (I : Type u) [Fintype I] (M : ℕ) : Nat.card (Slots I M) ≤ M := by
  rw [Slots,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card]
  exact (Nat.mul_le_mul_right (positions I M) (Nat.le_succ (Fintype.card I))).trans
    (Nat.mul_div_le _ _)

open Glue.Family
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
  {a M : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
  (F : SimpleBuild C.K) (A : Frame C M)

theorem room : A.A.aux.degree ≤ positions F.Index M := by
  have d : Fintype.card F.Index ≤ C.activeSize.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (FibreNode.positions F)
  rw [positions,Nat.le_div_iff_mul_le (Nat.succ_pos _),Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ d)).trans
    ((Nat.le_add_left _ A.A.base.degree).trans A.paid)

def route : FibreNode.Route (F.flat C.D) (FibreNode.nonab F) (Slots F.Index M) :=
  packed (FibreNode.nonab F) (from_batches F A.A.detects) (room F A)

end QIso.Supplement.OrbitLabels
