import Supplement.TableWeight.OuterPerm
import Supplement.TableWeight.LinearThreshold

/-!
# Soluble groups without any finite-group hypothesis

The small and regular permutation cases cover every primitive
soluble group. Above one quarter of the fourth power the linear
case would contain a quasisimple group. Saving two bits per block
pays the permutation charge and leaves the same two bits.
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

theorem primitive_four [Finite E] [Nontrivial E] (e : Elementary E p)
    (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H)) [IsSolvable H] :
    4 * Nat.card H ≤ Nat.card E^4 := by
  by_contra! big
  obtain ⟨_,_,_,_,_,i,_,t,_⟩ := elementary_section e irr prim big
  exact insoluble t (solvable_of_surjective (f := i.toMonoidHom) i.surjective)

theorem log_four [Finite E] [Nontrivial E] [IsSolvable H] :
    4 * Nat.card H ≤ Nat.card E^4 ↔
      weight.plusCyclic.total H ≤ 4 * bits E - 2 := by
  have test : lg (4 * Nat.card H) ≤ lg (Nat.card E^4) ↔
      4 * Nat.card H ≤ Nat.card E^4 :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
      (Nat.cast_pos.mpr (Nat.mul_pos (by decide) Nat.card_pos))
      (Nat.cast_pos.mpr (pow_pos Nat.card_pos _))).trans Nat.cast_le
  rw [←test,lg_mul (by decide) Nat.card_pos,lg_pow,Weight.account,soluble,xi_soluble,
    show lg 4 = 2 by rw [show 4 = 2^2 by decide,lg_pow]; norm_num [lg]]
  norm_num [bits,lg]
  constructor <;> intro t <;> linarith

theorem soluble_four [Finite E] [Nontrivial E] (e : Elementary E p)
    (irr : Irreducible H) [IsSolvable H] :
    4 * Nat.card H ≤ Nat.card E^4 := by
  rw [log_four]
  induction n : Nat.card E using Nat.strong_induction_on generalizing E with
  | h m ih =>
    cases isEmpty_or_nonempty (DirectBlocks H) with
    | inl prim => exact log_four.mp (primitive_four e irr prim)
    | inr block =>
      obtain ⟨D⟩ := block
      haveI := solvable_of_surjective D.perm.rangeRestrict_surjective
      apply block_budget (.inr ⟨rfl,inferInstance,irr⟩) D (soluble_permutation D.perm.range)
      intro i
      haveI := solvable_of_surjective (D.action i).rangeRestrict_surjective
      exact ih _ ((D.smaller i).trans_eq n) (e.image _ (D.onto i))
        (D.local_irreducible irr i) rfl

/-- The estimate used in the permutation traversal, including the
one-dimensional actions on fewer than four points. -/
theorem soluble_five [Finite E] [Nontrivial E] (e : Elementary E p)
    (irr : Irreducible H) [IsSolvable H] :
    16 * Nat.card H ≤ Nat.card E^5 := by
  by_cases mid : 4 ≤ Nat.card E
  · have v := Nat.mul_le_mul mid (soluble_four e irr)
    rw [←mul_assoc] at v
    exact v.trans_eq (pow_succ' _ _).symm
  have cap : 16 ≤ Nat.card E^4 := Nat.pow_le_pow_left
    (show 2 ≤ Nat.card E from Finite.one_lt_card) 4
  exact (Nat.mul_le_mul cap (tiny_space H (lt_of_not_ge mid))).trans_eq (pow_succ _ 4).symm

open Soluble in
theorem affine_bounds [Finite X] [Nontrivial X] (J : Subgroup (Perm X))
    [IsSolvable J] [IsPreprimitive J X] :
    4 * Nat.card J ≤ Nat.card X^5 ∧ 16 * Nat.card J ≤ Nat.card X^6 := by
  rcases subsingleton_or_nontrivial J with s|s
  · rw [Nat.card_unique,mul_one,mul_one]
    exact ⟨(by decide : 4 ≤ 2^5).trans (Nat.pow_le_pow_left Finite.one_lt_card 5),
      (by decide : 16 ≤ 2^6).trans (Nat.pow_le_pow_left Finite.one_lt_card 6)⟩
  obtain ⟨M,p,n,c,e⟩ := minimal_abelian J
  have t := normal_transitive c.nonzero
  haveI : IsSolvable (conjugate M).range :=
    solvable_of_surjective (conjugate M).rangeRestrict_surjective
  haveI : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr c.nonzero
  have lift {a r : ℕ} (h : a * Nat.card (conjugate M).range ≤ Nat.card M^r) :
      a * Nat.card J ≤ Nat.card X^(r+1) := by
    rw [normal_size e t] at h
    rw [← (conjugate M).ker.card_mul_index,index_ker,mul_left_comm,pow_succ']
    exact Nat.mul_le_mul (central_size t) h
  exact ⟨lift (soluble_four e c.irreducible),lift (soluble_five e c.irreducible)⟩

theorem affine_five [Finite X] [Nontrivial X] (J : Subgroup (Perm X))
    [IsSolvable J] [IsPreprimitive J X] :
    4 * Nat.card J ≤ Nat.card X^5 := (affine_bounds J).1

theorem affine_six [Finite X] [Nontrivial X] (J : Subgroup (Perm X))
    [IsSolvable J] [IsPreprimitive J X] :
    16 * Nat.card J ≤ Nat.card X^6 := (affine_bounds J).2

end QIso.Supplement.TableWeight
