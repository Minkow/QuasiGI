import Supplement.Paired.Pairing

/-!
# Independent coefficients

Each column used to change a coefficient may come from a different
direction. Only the resulting commutators are prescribed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Fusion
open Subgroup Multiplicative
universe v u
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Directions
variable (P : Directions I F G)

def Independent : Prop :=
  ∀ i : I, ∀ b : F, ∃ j s, P.column j s i = b ∧ ∀ k, k ≠ i → P.column j s k = 0

theorem complete (h : P.Independent) (a : I → F) (S : Finset I) :
    ∃ g : P.group, (∀ i ∈ S, P.coeff g i = a i) ∧ (∀ i ∉ S, P.coeff g i = 0) := by
  induction S using Finset.induction_on with
  | empty =>
    have t := (P.spec 1).unique P.read_one
    exact ⟨1,by simp,fun i _ => congrFun t i⟩
  | @insert i S n ih =>
    obtain ⟨g,b,c⟩ := ih
    obtain ⟨j,s,p,q⟩ := h i (a i)
    let y : P.group := ⟨P.x j s,P.x_mem _ _⟩
    have t : P.coeff (g*y) = P.coeff g + P.column j s :=
      (P.spec (g*y)).unique ((P.spec g).mul (P.read_generator j s) g.property)
    refine ⟨g*y,?_,?_⟩
    · intro k m
      rw [t,Pi.add_apply]
      rcases Finset.mem_insert.mp m with rfl|l
      · rw [c _ n,zero_add,p]
      rw [b k l,q k (by rintro rfl; exact n l),add_zero]
    intro k m
    rw [Finset.mem_insert,not_or] at m
    rw [t,Pi.add_apply,c _ m.2,q _ m.1,add_zero]

theorem surjective [Finite I] (h : P.Independent) : Function.Surjective P.record := by
  letI := Fintype.ofFinite I
  intro a
  obtain ⟨g,p,_⟩ := P.complete h a.toAdd Finset.univ
  exact ⟨g,congrArg ofAdd (show P.coeff g = a.toAdd from funext fun i => p i (Finset.mem_univ i))⟩

theorem index [Finite I] [Finite F] (h : P.Independent) :
    P.record.ker.index = Nat.card F ^ Nat.card I := by
  rw [index_ker,MonoidHom.range_eq_top.mpr (P.surjective h),card_top,
    Nat.card_congr (toAdd : Multiplicative (I → F) ≃ (I → F)),Nat.card_fun]

theorem enough [Finite G] [Finite I] [Finite F] (h : P.Independent)
    {m : ℕ} (n : 2*m ≤ Nat.card I) :
    Nat.card P.record.ker * (Nat.card F ^ m)^2 ≤ Nat.card P.group := by
  have k : (Nat.card F ^ m)^2 ≤ P.record.ker.index := by
    rw [←pow_mul,P.index h,mul_comm m]
    exact Nat.pow_le_pow_right Nat.card_pos n
  exact (Nat.mul_le_mul_left _ k).trans_eq (card_mul_index _)

end Directions

end QIso.Supplement.Fusion
