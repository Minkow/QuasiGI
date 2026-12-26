import Supplement.LowPolar.Levi
import Mathlib.RingTheory.AdjoinRoot

/-!
# A cyclic subgroup of order q + 1 in the special linear group

The map x ↦ x² + x identifies zero and minus one, so it misses a
value even in characteristic two. Multiplication in the resulting
quadratic extension gives the desired determinant-one matrices.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open Polynomial
variable (K) [Finite K]

theorem quadratic : ∃ f : K[X], Irreducible f ∧ f.natDegree = 2 := by
  have ns : ¬ Function.Surjective (fun x : K => x^2+x) := by
    intro s
    have e : (0 : K) = -1 := Finite.injective_iff_surjective.mpr s (by ring)
    exact (neg_ne_zero.mpr one_ne_zero) e.symm
  obtain ⟨c,h⟩ := not_forall.mp ns
  let f := (X : K[X])^2 + X + Polynomial.C (-c)
  have deg : f.natDegree = 2 := by
    simpa [f] using natDegree_quadratic (b := (1 : K)) (c := -c) (one_ne_zero : (1 : K) ≠ 0)
  have mon : f.Monic := by
    unfold f
    rw [add_assoc]
    apply monic_X_pow_add
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (by simp) (degree_C_le.trans_lt (by decide)))
  refine ⟨f,(mon.irreducible_iff_lt_natDegree_lt (fun u => ?_)).mpr ?_,deg⟩
  · rw [u,natDegree_one] at deg
    contradiction
  intro p mp k e
  rw [Finset.mem_Ioc,deg] at k
  rw [mp.eq_X_add_C (by omega),←sub_neg_eq_add,←map_neg] at e
  have r := dvd_iff_isRoot.mp e
  refine h ⟨-(p.coeff 0),?_⟩
  simpa only [IsRoot,f,eval_add,eval_pow,eval_X,eval_C,←sub_eq_add_neg,sub_eq_zero] using r

theorem extension :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L), Nonempty (Basis (Fin 2) K L) := by
  obtain ⟨f,h,t⟩ := quadratic K
  letI : Fact (Irreducible f) := ⟨h⟩
  exact ⟨AdjoinRoot f,inferInstance,inferInstance,⟨(AdjoinRoot.powerBasisAux h.ne_zero).reindex
    (finCongr t)⟩⟩

theorem nonsplit :
    ∃ a : Matrix.SpecialLinearGroup (Fin 2) K, orderOf a = Nat.card K + 1 := by
  obtain ⟨L,_,_,⟨b⟩⟩ := extension K
  letI : Finite L := Finite.of_injective b.equivFun b.equivFun.injective
  letI := Fintype.ofFinite K
  obtain ⟨u,t⟩ := IsCyclic.exists_generator (α := Lˣ)
  let ρ : L →ₐ[K] _root_.Matrix (Fin 2) (Fin 2) K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K L)
  have k : (ρ (u : L)).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (u.isUnit.map ρ)).ne_zero
  let a : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨(ρ (u : L))^(Nat.card K - 1),by
      rw [Matrix.det_pow,Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one _ k⟩
  have l : Nat.card K ^ 2 - 1 = (Nat.card K - 1)*(Nat.card K+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,←sq,mul_one]
    omega
  refine ⟨a,Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow,Matrix.SpecialLinearGroup.coe_one]
    change ((ρ (u : L))^(Nat.card K-1))^(Nat.card K+1) = 1
    have k := pow_orderOf_eq_one u
    rw [orderOf_eq_card_of_forall_mem_zpowers t,Nat.card_units,Nat.card_congr b.equivFun.toEquiv,
      Nat.card_fun,Nat.card_fin,l] at k
    rw [←pow_mul,←map_pow,←Units.val_pow_eq_pow_val,k,Units.val_one,map_one]
  let m := orderOf a
  have h : a^m = 1 := pow_orderOf_eq_one _
  have z := congrArg (fun y : Matrix.SpecialLinearGroup (Fin 2) K => y.val) h
  change (a^m).val = (1 : Matrix.SpecialLinearGroup (Fin 2) K).val at z
  rw [Matrix.SpecialLinearGroup.coe_pow,Matrix.SpecialLinearGroup.coe_one] at z
  change ((ρ (u : L))^(Nat.card K-1))^m = 1 at z
  rw [←pow_mul,←map_pow,←map_one ρ] at z
  have e : u ^ ((Nat.card K - 1)*m) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    exact ρ.injective z)
  have q : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have d := orderOf_dvd_of_pow_eq_one e
  rw [orderOf_eq_card_of_forall_mem_zpowers t,Nat.card_units,Nat.card_congr b.equivFun.toEquiv,
    Nat.card_fun,Nat.card_fin,l] at d
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) d

end QIso.Supplement.SmallRank
