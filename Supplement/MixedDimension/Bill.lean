import Supplement.MixedDimension.Search
import Quasigroup.MixedBudget
import Quasigroup.SolubleTheorem

/-!
# A single potential for the two kinds of split

The block count need not multiply the maximum image size a second
time. An orbit of k blocks reduces the dimension of each child by k.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MixedDimension
open Short Schreier Glue Gluing Tensor Soluble.Linear Mixed
universe u v w r t

section
open Soluble Equiv MulAction
variable {G : Type u} [Group G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] {S : List G} {D : Finset Y} {R : Finset (Y × Y)}

theorem division (d : Division S D R) (h : SolubleOn S Y) :
    Nat.card d.action.range ≤ (blocks D R).card^5 := by
  have eq : Nat.card (Label D R) = (blocks D R).card := by
    rw [Label,Nat.card_eq_fintype_card,Fintype.card_coe]
  haveI : Nontrivial (Label D R) := Finite.one_lt_card_iff_nontrivial.mp (eq.symm ▸ d.many)
  haveI := d.solvable h
  rcases subsingleton_or_nontrivial d.action.range with t|t
  · rw [Nat.card_unique]
    exact pow_pos (lt_trans Nat.zero_lt_one d.many) _
  haveI := d.primitive_if_moves
  rw [←eq]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (TableWeight.affine_five _)

theorem five (h : SolubleOn S Y) (n : ℕ) : Soluble.Bound S Y 5 n :=
  fun _ le _ _ _ d => division d (h.restrict le)

theorem execute {P : Y → G → Prop} {U : List Y} (atom : Atomic G Y)
    {member : G → List G → Bool} (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
    (task : Local P) (one : Single P atom) (u : G) (inv : Invariant S U.toFinset)
    (sol : SolubleOn S Y) :
    let z := Soluble.execute atom member u S U
    (reply z.state).Correct (GoalAt P u S U) ∧
      z.nodes ≤ U.toFinset.card^7 ∧ z.leaves ≤ U.toFinset.card^6 :=
  bounded atom ok task one u inv (five sol _)

end

def cost (k a : ℕ) := k * a^10

def bill (N a : ℕ) := cost (1+N) a

variable {k a b n N : ℕ}

theorem leaf (h : 0 < a) : 1 + a^10 * N ≤ bill N a := by
  rw [bill,cost,add_mul,one_mul,mul_comm N]
  exact Nat.add_le_add_right (pow_pos h _) _

theorem add (h : a+b ≤ n) : cost N a + cost N b ≤ cost N n := by
  rw [cost,cost,cost,←mul_add,pow_succ a 9,pow_succ b 9,pow_succ n 9]
  apply Nat.mul_le_mul_left
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : a ≤ n) 9))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : b ≤ n) 9))).trans ?_
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ h

theorem blocks_bill (h : k*a ≤ n) (pos : 0 < k) : k^6 * cost N a ≤ cost N n := by
  rw [cost,cost,mul_left_comm]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by decide : 6 ≤ 10))).trans
    (by rw [←mul_pow];exact Nat.pow_le_pow_left h _)

theorem reserve (h : a ≤ n) : bill N a ≤ budget N n := by
  rw [bill,cost,budget,mul_comm]
  have step : n^10 ≤ n^11 := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp
    exact Nat.pow_le_pow_right pos (by decide)
  apply Nat.mul_le_mul ((Nat.pow_le_pow_left h _).trans step)
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _

variable {p : ℕ} [Fact p.Prime] {M : Type v} [AddCommGroup M] [Finite M]
    {D : Type r} [Group D] [DistribMulAction D M] {U : AddSubgroup M}

theorem binary (p : ℕ) [Fact p.Prime] (M : Type*) [Finite M] [Nonempty M] : dim p M ≤ width M := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  exact (Nat.pow_le_pow_left (Fact.out (p := p.Prime)).two_le _).trans
    (Nat.pow_log_le_self p Nat.card_pos.ne')

theorem sub_cost (U : AddSubgroup M) :
    cost N (dim p (M ⧸ U)) + cost N (dim p U) ≤ cost N (dim p M) := by
  apply add
  apply Nat.le_log_of_pow_le (Fact.out (p := p.Prime)).one_lt
  rw [pow_add,U.card_eq_card_quotient_mul_card_addSubgroup]
  exact Nat.mul_le_mul (Nat.pow_log_le_self p Nat.card_pos.ne')
    (Nat.pow_log_le_self p Nat.card_pos.ne')

theorem orbit_cost (z : OrbitSum (additiveRep D M) U) :
    Fintype.card (Family (additiveRep D M) U)^6 * cost N (dim p U) ≤ cost N (dim p M) := by
  apply blocks_bill _ Fintype.card_pos
  apply Nat.le_log_of_pow_le (Fact.out (p := p.Prime)).one_lt
  rw [Nat.mul_comm,pow_mul,←z.card]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self p Nat.card_pos.ne') _

theorem sub (U : AddSubgroup M) :
    bill N (dim p (M ⧸ U)) + bill N (dim p U) ≤ bill N (dim p M) := sub_cost U

theorem orbit (z : OrbitSum (additiveRep D M) U) :
    Fintype.card (Family (additiveRep D M) U)^6 * bill N (dim p U) ≤ bill N (dim p M) :=
  orbit_cost z

end QIso.Supplement.MixedDimension
