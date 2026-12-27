import Supplement.LongCycle.Support

/-!
# Parity of involutions in a simple group

An involution in an even permutation action moves a multiple
of four points. The sign is trivial for any nonabelian simple
group, independently of the choice of the action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

def EvenAction (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop :=
  ∀ a : G, orderOf a = 2 →
    Nat.card (Function.fixedPoints (toPermHom G X a)) ≡ Nat.card X [MOD 4]

theorem all_even [Fintype X] [DecidableEq X] [IsSimpleGroup G]
    (na : Diagonal.Nonabelian G) (a : G) : Perm.sign (toPermHom G X a) = 1 := by
  let f := Perm.sign.comp (toPermHom G X)
  have m : ⁅(⊤ : Subgroup G),⊤⁆ ≤ f.ker := by
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  rw [Diagonal.perfect na] at m
  exact m (mem_top a)

def Signed (G : Type v) (X : Type u) [Group G] [MulAction G X] : Prop :=
  ∀ [Fintype X] [DecidableEq X] (g : G), Perm.sign (toPermHom G X g) = 1

theorem signed [IsSimpleGroup G] (na : Diagonal.Nonabelian G) : Signed G X :=
  fun g => all_even na g

theorem Signed.even [Finite X] [FaithfulSMul G X]
    (v : Signed G X) : EvenAction G X := by
  intro a h
  letI := Fintype.ofFinite X
  obtain ⟨k,_,b,t,_⟩ := prime_type ((orderOf_injective _ (faithful_action G X) a).trans h)
  have u := v a
  rw [Perm.sign_of_cycleType,b,Multiset.sum_replicate,smul_eq_mul,
    Multiset.card_replicate] at u
  have e : Even (k*2+k) := by
    rcases Nat.even_or_odd (k*2+k) with q|q
    · exact q
    rw [q.neg_one_pow] at u
    exact (by decide : (-1 : ℤˣ) ≠ 1) u |>.elim
  rw [Nat.even_iff] at e
  unfold Nat.ModEq
  omega

theorem even_action [Finite X] [FaithfulSMul G X] [IsSimpleGroup G]
    (na : Diagonal.Nonabelian G) : EvenAction G X := Signed.even (signed na)

end QIso.Supplement.Witt
