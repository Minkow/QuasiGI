import Supplement.RootAction.Chart

/-!
# Identifying the Sylow action

Only infinity is fixed by the full root group. Hence its
normalizer is the point stabilizer. The order calculation makes
the root group a Sylow subgroup when the torus has coprime order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Equiv Perm Subgroup MulAction
universe v
variable {G X A : Type v} [Group G] [Zero X] [Group A]

namespace RootAction
variable (R : RootAction G X A)

variable [Finite X] [Finite G]

omit [Finite X] in
theorem torus_normalizes (a : A) : R.d a ∈ R.roots.normalizer := by
  apply Subgroup.mem_normalizer_fintype
  intro g h
  obtain ⟨x,rfl⟩ := (R.range_u _).mp h
  exact R.normalizes a x

omit [Finite X] [Finite G] in
theorem common [Nontrivial X] {y : Option X} (fix : ∀ x, R.act (R.u x) y = y) : y = none := by
  obtain _|p := y
  · rfl
  have h := Option.some.inj ((R.act (R.u p)).injective ((R.origin p).trans (fix p).symm))
  obtain ⟨q,n⟩ := exists_ne (0 : X)
  subst p
  exact (n (Option.some.inj ((R.origin q).symm.trans (fix q)))).elim

omit [Finite X] in
theorem normalizer [Nontrivial X] (g : G) :
    g ∈ R.roots.normalizer ↔ R.act g none = none := by
  constructor
  · intro h
    apply R.common
    intro x
    obtain ⟨y,e⟩ := (R.range_u _).mp ((Subgroup.mem_normalizer_iff''.mp h _).mp (R.mem x))
    have k := R.top y
    rw [e,map_mul,map_mul,map_inv,mul_apply,mul_apply] at k
    simpa only [apply_inv_self] using congrArg (R.act g) k
  intro h
  obtain ⟨x,a,rfl⟩ := R.affine h
  exact R.roots.normalizer.mul_mem (Subgroup.le_normalizer (R.mem _)) (R.torus_normalizes a)

variable {p : ℕ} [Fact p.Prime]

structure Orders (X A : Type v) (p : ℕ) : Prop where
  power : ∃ n > 0, Nat.card X = p^n
  coprime : ¬ p ∣ Nat.card A

variable (h : Orders X A p)
include h

omit [Finite X] [Finite G] [Fact p.Prime] in
theorem power : IsPGroup p R.roots := by
  obtain ⟨n,_,b⟩ := h.power
  exact IsPGroup.of_card (R.roots_order.trans b)

omit [Finite G] in
theorem index : ¬ p ∣ R.roots.index := by
  obtain ⟨n,m,b⟩ := h.power
  have d : p ∣ Nat.card X := b.symm ▸ dvd_pow_self p m.ne'
  have e := R.roots.index_mul_card
  rw [R.order,R.roots_order,mul_comm (Nat.card X) (Nat.card A),←mul_assoc] at e
  have k := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := X)) e
  rw [k,(Fact.out : p.Prime).dvd_mul]
  rintro (a|a)
  · exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right d).mp a)
  exact h.coprime a

def sylow : Sylow p G := (R.power h).toSylow (R.index h)

def other : Sylow p G := R.w • R.sylow h

variable [Nontrivial X]

theorem first_iff (g : G) : g • R.sylow h = R.sylow h ↔ R.act g none = none :=
  Sylow.smul_eq_iff_mem_normalizer.trans (R.normalizer g)

theorem distinct : R.other h ≠ R.sylow h := by
  intro e
  exact Option.some_ne_none _ (R.exchange.symm.trans ((R.first_iff h _).mp e))

theorem second_iff (g : G) : g • R.other h = R.other h ↔ R.act g (some 0) = some 0 := by
  rw [other,←inv_smul_eq_iff,←mul_smul,←mul_smul,R.first_iff,map_mul,map_mul,map_inv,
    mul_apply,mul_apply,R.exchange]
  exact ⟨fun k => by simpa only [apply_inv_self,R.exchange] using congrArg (R.act R.w) k,
    fun k => by rw [k]; simpa only [R.exchange] using inv_apply_self (R.act R.w) none⟩

theorem moves : Unital.moves (R.sylow h) (R.other h) := by
  intro Z n
  obtain ⟨g,rfl⟩ := exists_smul_eq G (R.sylow h) Z
  obtain ⟨x,k⟩ := Option.ne_none_iff_exists.mp (mt (R.first_iff h g).mpr n)
  refine ⟨R.u x,R.mem x,?_⟩
  rw [other,←inv_smul_eq_iff,←mul_smul,←mul_smul,R.first_iff,map_mul,map_mul,map_inv,
    mul_apply,mul_apply,R.exchange,R.origin,k,inv_apply_self]

end RootAction

end QIso.Supplement
