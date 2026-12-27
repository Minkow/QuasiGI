import Quasigroup.LinearInduction
import Supplement.TableWeight.Permutation

/-!
# The sharper linear estimate

Each block saves two units for the group acting on the blocks.
We keep the coefficient variable. A numerical primitive linear
bound at forty gives forty-two, and the centralizer argument
gives fifteen halves by keeping the additive saving.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Subgroup Finset
universe u

theorem flag {V : Type u} [CommGroup V] [Finite V] {K : Subgroup (MulAut V)}
    {A : Subgroup V} (h : Stable K A) :
    weight.total K ≤ weight.total h.subAction.range + weight.total h.quotAction.range := by
  haveI := h.abelian
  rw [weight.image h.subAction,weight.image h.both,soluble h.both.ker,zero_add,add_comm]
  exact add_le_add le_rfl (Weight.projected positive h.quotAction _)

variable {p : ℕ} {E : Type u} [Group E] {H : Subgroup (MulAut E)} {w : Weight.{u}}

def LinearChoice (w : Weight.{u}) (H : Subgroup (MulAut E)) :=
  w = weight ∨ w = weight.plusCyclic ∧ IsSolvable H ∧ Irreducible H

theorem LinearChoice.positive (h : LinearChoice w H) : w.Positive := by
  rcases h with rfl|⟨rfl,_⟩
  · exact TableWeight.positive
  exact Weight.plus_positive TableWeight.positive

theorem LinearChoice.local_action (h : LinearChoice w H) (D : DirectBlocks H) (i : D.I) :
    LinearChoice w (D.action i).range := by
  rcases h with rfl|⟨rfl,sol,irr⟩
  · exact .inl rfl
  exact .inr ⟨rfl,solvable_of_surjective (D.action i).rangeRestrict_surjective,
    D.local_irreducible irr i⟩

theorem irreducible (jp : PrimitiveLinear.{u} 40) [Finite E] [Nontrivial E]
    (e : Elementary E p) (h : LinearChoice w H) (irr : Irreducible H)
    (prim : IsEmpty (DirectBlocks H)) : w.total H ≤ 40 * bits E := by
  rcases jp E p e H irr prim with small|⟨D,n,low,s,na⟩
  · rcases h with rfl|⟨rfl,_⟩
    · exact mass_bits.trans small
    exact (plus_bits _).trans small
  have eq : w = weight := by
    rcases h with a|⟨_,sol,_⟩
    · exact a
    haveI : IsSolvable (centralQuotient D) :=
      solvable_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center D))
    obtain ⟨x,y,ne⟩ := na
    exact (ne (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance x y)).elim
  subst w
  let ρ := (MulAut.toPerm E).comp (H.subtype.comp D.subtype)
  have inj : Function.Injective ρ := fun x y he => Subtype.ext (Subtype.ext
    (MulEquiv.ext (fun t => DFunLike.congr_fun he t)))
  have main : indexMass D ≤ bits E := center_small ρ inj na
  have extension := weight.extension (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)
  rw [QuotientGroup.ker_mk'] at extension
  rw [extension]
  linarith [show weight.total D ≤ 3 * indexMass D from compare_mass.2.2,
    mass_bits (G := H ⧸ D), bits_nonneg E]

structure LinearPrice (w : Weight.{u}) (k : ℝ) : Prop where
  floor : 9/2 ≤ k
  single : ∀ {A : Type u} [Group A] [Finite A] [Nontrivial A]
    {p : ℕ} {D : Subgroup (MulAut A)}, Elementary A p → LinearChoice w D →
    Irreducible D → IsEmpty (DirectBlocks D) → w.total D ≤ k * bits A - 2

theorem numerical (jp : PrimitiveLinear.{u} 40) : LinearPrice w 42 := by
  refine ⟨by norm_num,?_⟩
  intro A _ _ _ p D e h irr prim
  linarith only [irreducible jp e h irr prim, space_bit A]

variable {k : ℝ}

theorem block_budget [Finite E] (h : LinearChoice w H) (D : DirectBlocks H)
    {saving : ℝ}
    (per : w.total D.perm.range ≤ saving * ((Fintype.card D.I:ℝ)-1))
    (ih : ∀ i, w.total (D.action i).range ≤ k * bits (D.V i) - saving) :
    w.total H ≤ k * bits E - saving := by
  have total := (Weight.subdirect h.positive univ D.part D.detect).trans
    (sum_le_sum (fun i _ => (D.local_charge h.positive i).trans (ih i)))
  rw [sum_sub_distrib,← mul_sum,← D.size,sum_const,nsmul_eq_mul,card_univ] at total
  rw [w.image D.perm]
  exact (add_le_add total per).trans (le_of_eq (by ring))

theorem linear_induction [Finite E] [Nontrivial E] (order : Priced w)
    (jp : LinearPrice w k) (e : Elementary E p) (h : LinearChoice w H) :
    w.total H ≤ k * bits E-2 := by
  induction n : Nat.card E using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases irr : Irreducible H
    · cases isEmpty_or_nonempty (DirectBlocks H) with
      | inl prim =>
        exact jp.single e h irr prim
      | inr blocks =>
        obtain ⟨D⟩ := blocks
        apply block_budget h D (order D.perm.range)
        intro i
        exact ih _ ((D.smaller i).trans_eq n) (e.image _ (D.onto i)) (h.local_action D i) rfl
    have eq : w = weight := h.resolve_right (fun u => irr u.2.2)
    subst w
    letI : CommGroup E := { ‹Group E› with mul_comm := e.comm }
    unfold Factors.Irreducible at irr
    push_neg at irr
    obtain ⟨A,ha,hb,ht⟩ := irr
    haveI : Nontrivial A := (nontrivial_iff_ne_bot _).mpr hb
    haveI : Nontrivial (E ⧸ A) := by
      by_contra! sub
      exact ht (index_eq_one.mp (A.index_eq_card.trans Nat.card_unique))
    have sa : Nat.card A < m := by
      rw [← n]
      exact lt_of_le_of_ne A.card_le_card_group (fun e => ht (A.eq_top_of_card_eq e))
    have sq : Nat.card (E ⧸ A) < m := by
      rw [← n,A.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
    have b := ih _ sa (e.subgroup A) (H := ha.subAction.range) (.inl rfl) rfl
    have q := ih _ sq (e.image _ (QuotientGroup.mk'_surjective A))
      (H := ha.quotAction.range) (.inl rfl) rfl
    refine (flag ha).trans ((add_le_add b q).trans ?_)
    rw [Stable.split A]
    linarith

theorem linear [Finite E] (order : Priced weight.{u}) (jp : LinearPrice weight.{u} k)
    (e : Elementary E p) (H : Subgroup (MulAut E)) : weight.total H ≤ k * bits E := by
  rcases subsingleton_or_nontrivial E with t|t
  · haveI : Subsingleton H := ⟨fun x y => Subtype.ext
      (MulEquiv.ext fun _ => Subsingleton.elim _ _)⟩
    rw [soluble]
    simp [bits,Nat.card_unique]
  · have h := linear_induction order jp (p := p) (H := H) (w := weight)
      e (.inl rfl)
    exact h.trans (sub_le_self _ (by norm_num))

end QIso.Supplement.TableWeight
