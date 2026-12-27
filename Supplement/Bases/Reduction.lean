import Supplement.Bases.Minimum

/-!
# A common external premise for the two order estimates

The premise concerns only faithful primitive actions with socle
outside the alternating, classical, Suzuki, small Ree and rank-two
root presentations.
The classification of short bases remains an explicit hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Primitive Factors Diagonal Overlap
universe v

def BaseInput : Prop :=
  ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ ExplicitModel T →
      ∀ J : Subgroup (MulAut T), ContainsInner J → 2^26 < Nat.card J →
        ∀ (X : Type v) [Finite X] [Nontrivial X] [MulAction J X],
          MulAction.IsPreprimitive J X → Function.Injective (MulAction.toPermHom J X) →
            Bases.HasBase J X (Bases.length (Nat.card X))

theorem BaseInput.cosets (a : BaseInput.{v}) {T : Type v} [Group T] [Finite T]
    [IsSimpleGroup T] (na : Nonabelian T) (other : ∀ l, ¬ Factors.Alternating T l)
    (cl : ¬ ExplicitModel T) {J : Subgroup (MulAut T)} (h : ContainsInner J)
    {B : Subgroup J} (m : IsCoatom B) (k : ¬ (inside h).range ≤ B)
    (y : 2^26 < Nat.card J) : Bases.HasBase J (J ⧸ B) (Bases.length (Nat.card (J ⧸ B))) := by
  have d := coset_degree h na k
  rw [B.index_eq_card] at d
  haveI : Nontrivial (J ⧸ B) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact a T na other cl J h y _ (coset_primitive m) (coset_faithful h k)

theorem BaseInput.order (a : BaseInput.{v}) : OrderInput.{v} := by
  intro T _ _ _ na other cl J h B m miss y
  rw [B.index_eq_card]
  exact (a.cosets na other cl h m miss y).cost (coset_faithful h miss) y

theorem BaseInput.minimum (a : BaseInput.{v}) {T : Type v} [Group T] [Finite T]
    [IsSimpleGroup T] (na : Nonabelian T) (other : ∀ l, ¬ Factors.Alternating T l)
    (cl : ¬ ExplicitModel T) (b : 2^26 < Nat.card T) :
    Nat.card T ≤ leastIndex T ^ 7 := by
  obtain ⟨J,h,B,m,k,n,d⟩ := Bases.inner_action na
  have y := (a.cosets na other cl h m k (by rwa [n])).order
  rw [←B.index_eq_card] at y
  have v : 0 < B.index := lt_of_lt_of_le (by decide) (coset_degree h na k)
  rw [←n,←d]
  exact y.trans (Nat.pow_le_pow_right v (Bases.length_le _))

theorem BaseInput.test (a : BaseInput.{v}) (p : PairInput.{v}) : SimpleOrderInput.{v} := by
  intro T _ _ _ na other cl _
  exact (Bases.square (a.minimum na other cl)).of_bound (Index.aut_pair (p.residual T na other cl))

end QIso.Supplement
