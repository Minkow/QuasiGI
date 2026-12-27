import Supplement.TableWeight.OuterPerm
import Supplement.TableWeight.Seventh

/-!
# Soluble groups without any finite-group hypothesis

The small and regular permutation cases cover every primitive
soluble group. Above the seventh power the linear case would
contain a quasisimple group. Saving four bits on each linear
block gives the eighth and ninth powers respectively.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Equiv Subgroup MulAction Overlap Primitive
universe u
set_option maxHeartbeats 540000

variable {X E : Type u} [Group E] {p : ℕ} {H : Subgroup (MulAut E)}

theorem soluble_permutation [Fintype X] [Nonempty X] (J : Subgroup (Perm X)) [IsSolvable J] :
    weight.plusCyclic.total J ≤ 2*((Fintype.card X:ℝ)-1) := by
  refine close_if True (Weight.plus_positive positive) ?_ J (fun _ => inferInstance)
  intro Y _ _ K _ sol prim _
  letI := sol trivial
  haveI : Nontrivial Y := by
    by_contra! s
    exact (not_subsingleton K) inferInstance
  rw [← Nat.card_eq_fintype_card]
  rcases order_or_nonregular prim K.subtype_injective with small|⟨M,a,_,big⟩
  · exact (plus_bits K).trans small
  letI := a.normal
  haveI := Primitive.transitive K.subtype_injective prim a.nonzero
  obtain ⟨T,_,_,q,f,x,y,h⟩ := simple_factor a (nonabelian K.subtype_injective big)
  haveI : IsSolvable T := solvable_of_surjective f
  exact (h (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance x y)).elim

theorem primitive_eight [Finite E] [Nontrivial E] (e : Elementary E p)
    (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H)) [IsSolvable H] :
    16 * Nat.card H ≤ Nat.card E^8 := by
  have pos : 0 < Nat.card E := Nat.card_pos
  by_cases hi : 16 ≤ Nat.card E
  · have small : Nat.card H ≤ Nat.card E^7 := by
      by_contra! big
      obtain ⟨P,_,_,i,t⟩ := elementary_section e irr prim big
      exact insoluble t (solvable_of_surjective (f := i.toMonoidHom) i.surjective)
    exact (Nat.mul_le_mul hi small).trans_eq (pow_succ' _ _).symm
  have size := small_space H (lt_of_not_ge hi)
  have cap : 16 ≤ Nat.card E^5 := (by decide : 16 ≤ 2^5).trans
    (Nat.pow_le_pow_left (show 2 ≤ Nat.card E from Finite.one_lt_card) 5)
  exact (Nat.mul_le_mul cap size).trans_eq (pow_add _ 5 3).symm

theorem log_eight [Finite E] [Nontrivial E] [IsSolvable H] :
    16 * Nat.card H ≤ Nat.card E^8 ↔
      weight.plusCyclic.total H ≤ 8 * bits E - 4 := by
  have test : lg (16 * Nat.card H) ≤ lg (Nat.card E^8) ↔
      16 * Nat.card H ≤ Nat.card E^8 :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
      (Nat.cast_pos.mpr (Nat.mul_pos (by decide) Nat.card_pos))
      (Nat.cast_pos.mpr (pow_pos Nat.card_pos _))).trans Nat.cast_le
  rw [←test,lg_mul (by decide) Nat.card_pos,lg_pow,Weight.account,soluble,xi_soluble,
    show lg 16 = 4 by rw [show 16 = 2^4 by decide,lg_pow]; norm_num [lg]]
  norm_num [bits,lg]
  constructor <;> intro t <;> linarith

theorem soluble_eight [Finite E] [Nontrivial E] (e : Elementary E p)
    (irr : Irreducible H) [IsSolvable H] :
    16 * Nat.card H ≤ Nat.card E^8 := by
  rw [log_eight]
  induction n : Nat.card E using Nat.strong_induction_on generalizing E with
  | h m ih =>
    cases isEmpty_or_nonempty (DirectBlocks H) with
    | inl prim => exact log_eight.mp (primitive_eight e irr prim)
    | inr block =>
      obtain ⟨D⟩ := block
      haveI := solvable_of_surjective D.perm.rangeRestrict_surjective
      have charge : weight.plusCyclic.total D.perm.range ≤
          4 * ((Fintype.card D.I:ℝ)-1) := by
        have one : (1:ℝ) ≤ Fintype.card D.I :=
          by exact_mod_cast (show 1 ≤ Fintype.card D.I from Fintype.card_pos)
        linarith [soluble_permutation D.perm.range]
      apply block_budget (.inr ⟨rfl,inferInstance,irr⟩) D charge
      intro i
      haveI := solvable_of_surjective (D.action i).rangeRestrict_surjective
      exact ih _ ((D.smaller i).trans_eq n) (e.image _ (D.onto i))
        (D.local_irreducible irr i) rfl

open Soluble in
theorem affine_nine [Finite X] [Nontrivial X] (J : Subgroup (Perm X))
    [IsSolvable J] [IsPreprimitive J X] :
    16 * Nat.card J ≤ Nat.card X^9 := by
  rcases subsingleton_or_nontrivial J with s|s
  · rw [Nat.card_unique,mul_one]
    exact (by decide : 16 ≤ 2^9).trans (Nat.pow_le_pow_left Finite.one_lt_card 9)
  obtain ⟨M,p,n,c,e⟩ := minimal_abelian J
  have t := normal_transitive c.nonzero
  haveI : IsSolvable (conjugate M).range :=
    solvable_of_surjective (conjugate M).rangeRestrict_surjective
  haveI : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr c.nonzero
  have a := soluble_eight e c.irreducible
  rw [normal_size e t] at a
  rw [← (conjugate M).ker.card_mul_index,index_ker,mul_left_comm,pow_succ']
  exact Nat.mul_le_mul (central_size t) a

end QIso.Supplement.TableWeight
