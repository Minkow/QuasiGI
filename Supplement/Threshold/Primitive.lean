import Supplement.Threshold.Bounds
import Supplement.Threshold.Choice
import Supplement.SmallIndexProof

/-!
# The primitive law from the residual automorphism bound

Take one actual simple submodule. Use its multiplicity and the
ambient conjugation action before calling the family comparison.
Return the same submodule, up to its explicit scalar descent.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u w

namespace Threshold

/-- At multiplicity one every ambient element is an implementer on
the module. With several copies, two powers of its size fit in the
ambient space and the linear centralizer estimate pays the rest. -/
theorem copy_index {P V U : Type v} [Group P] [AddCommGroup V] [AddCommGroup U]
    [Finite P] [Finite V] [Finite U] {π : P →* AddAut V}
    {R : Subgroup P} [R.Normal] {ρ : R →* AddAut U}
    (mono : Function.Injective π) (ι : U →+ V) (inj : Function.Injective ι)
    (hit : ∀ g x, ι (ρ g x) = π g.val (ι x))
    (copies : Nat.card U = Nat.card V ∨ Nat.card U^2 ≤ Nat.card V)
    (central : Nat.card (centralizer (R : Set P)) ≤ Nat.card V)
    (amb : Nat.card P ≤ Nat.card (Implementer.Additive ρ) * Nat.card (centralizer (R : Set P)))
    (price : Nat.card (Implementer.Additive ρ) ≤ Nat.card U ^ 2 * Nat.card R) :
    R.index ≤ Nat.card V ^ 2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := R))
  rw [index_mul_card]
  rcases copies with same|many
  · let e := AddEquiv.ofBijective ι ((Nat.bijective_iff_injective_and_card ι).mpr ⟨inj,same⟩)
    exact (bound mono e hit).trans (price.trans_eq (by rw [same]))
  exact (amb.trans (Nat.mul_le_mul
    (price.trans (Nat.mul_le_mul_right _ many)) central)).trans_eq (by ring)

end Threshold

/-- The constituent, index and centralizer all refer to the same
normal quasisimple subgroup. The search uses the weaker fifth power
stored in its original anchor. -/
theorem primitive_with_index (p : ℕ) [Fact p.Prime] (input : AutOrderInput.{v} p)
    (Q : Problem.{u,v,w} p) (pos : 0 < Q.a) (irr : Q.Irreducible) (prim : NaturalAction.Primitive Q)
    (big : p^(40*Q.a) < Q.imageSize) :
    ∃ A : Q.Anchor, Constituent A.R ∧ A.R.index ≤ Nat.card Q.X ^ 2 ∧
      Nat.card (centralizer (A.R : Set Q.Marginal)) ≤ Nat.card Q.X := by
  letI : Nontrivial Q.X := finrank_pos_iff.mp pos
  have card (k : ℕ) : Nat.card Q.X ^ k = p^(k*Q.a) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card,
      ←pow_mul,mul_comm]
  have price : Nat.card Q.X^40 < Nat.card Q.Marginal := by rw [card]; exact big
  have i := marginal_irr (N := ⊤) irr
  have j := marginal_prim (N := ⊤) prim
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame i j
  obtain ⟨R,n,q,central⟩ := A.fourth i j
    ((Nat.pow_le_pow_right Nat.card_pos (by decide : 4 ≤ 40)).trans_lt price)
  obtain ⟨D,U,_,_,_,_,_,_,_,ρ,ι,inj,hit,copies,faith,lin,d,_,amb⟩ :=
    Implementer.summand Q.Marginal.subtype R (marginal_irr irr) (marginal_prim prim)
      Q.Marginal.subtype_injective p
  obtain ⟨dim,strict⟩ := Threshold.bounds Q.Marginal.subtype_injective q
    (central.trans (Nat.le_self_pow (by decide) _)) price
    ι inj hit copies lin d amb
  have a := Threshold.choice p input q faith lin d dim strict
  have cost := Implementer.classified_cost p q faith lin d (by omega) a
  have index := Threshold.copy_index Q.Marginal.subtype_injective ι inj hit copies central amb cost
  have loose : R.index ≤ p^(5*Q.a) := by
    rw [←card]
    exact index.trans (Nat.pow_le_pow_right Nat.card_pos (by decide : 2 ≤ 5))
  letI : Module (ZMod p) U := SmallIndex.prime p D U
  let E : Embedded R := ⟨U,ρ,ι,inj,hit⟩
  exact ⟨⟨R,n,q,loose⟩,constituent_of E q faith lin d
    (by change 35 < finrank D U; omega) a,index,central⟩

theorem primitive_of_automorphisms (p : ℕ) [Fact p.Prime] (input : AutOrderInput.{v} p) :
    PrimitiveLaw.{u,v,w} p 40 := by
  intro Q pos irr prim big
  obtain ⟨A,c,_,_⟩ := primitive_with_index p input Q pos irr prim big
  exact ⟨A,c⟩

theorem primitive_of_test (p : ℕ) [Fact p.Prime] (test : SimpleOrderInput.{v}) :
    PrimitiveLaw.{u,v,w} p 40 :=
  primitive_of_automorphisms p (test.bound p)

end QIso.Supplement
