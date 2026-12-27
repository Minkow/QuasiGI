import Supplement.RootQuotient.Extreme
import Supplement.RootQuotient.Segment
import Supplement.RootBrackets.Product

/-!
# Separating the E-coordinate

Collection and reflection give a nonzero coordinate at
parameter one. The simple-root weights give its value for
arbitrary parameters, without any additivity assumption.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Orientation
variable (o : Orientation P C i) (R : Relations C) [Finite G]
include o R
open Apartment
variable [Finite F] [Finite K]

theorem unique_E {m n : G} {u v : F} (a : m ∈ C.segment (!i) 2 5)
    (b : n ∈ C.segment (!i) 2 5) (e : m * P.E u = n * P.E v) : u = v := by
  have r : P.E u * (P.E v)⁻¹ = m⁻¹ * n := by
    rw [eq_inv_mul_iff_mul_eq,←mul_assoc,e,mul_inv_cancel_right]
  have h : P.E u * (P.E v)⁻¹ ∈ C.root (!i) 1 := (C.root (!i) 1).mul_mem
    (at_root o.penultimate u) ((C.root (!i) 1).inv_mem (at_root o.penultimate v))
  have t : P.E u * (P.E v)⁻¹ ∈ C.tail (!i) (1+1) := by
    rw [r]
    exact C.within (!i) (by decide : 5 ≤ 6) ((C.segment (!i) 2 5).mul_mem
      ((C.segment (!i) 2 5).inv_mem a) b)
  exact P.E_injective (mul_inv_eq_one.mp (R.unique (!i) 1 h t))

theorem start_E :
    ∃ e : F, e ≠ 0 ∧ ∃ m ∈ C.segment (!i) 2 5, ⁅P.A 1,P.B 1⁆ = m * P.E e := by
  have k := at_root (o.b5 R) 1
  have h : P.B 1 ≠ 1 := fun e => one_ne_zero (P.long.inj (e.trans P.long.zero.symm))
  have a := R.extreme (!i) k h
  rw [o.oneA] at a
  have t := commutator_le.mp (R.internal (!i) (by decide : 0 < 5) (by decide))
    _ (at_root o.a0 1) _ k
  obtain ⟨m,d,w,u,r⟩ := R.collect_segment (!i) (by decide : 1 < 5) (by decide) t
  obtain ⟨e,rfl⟩ := show w ∈ Set.range P.E by rw [o.penultimate]; exact u
  refine ⟨e,?_,m,d,r.symm⟩
  intro n
  apply a
  rwa [←r,n,P.init_E,mul_one]

theorem leading (S : Apartment P) :
    ∃ e : F, e ≠ 0 ∧ ∀ x : K, ∃ m ∈ C.segment (!i) 2 5,
      ⁅P.A x,P.B 1⁆ = m * P.E (P.N x * e) := by
  obtain ⟨e,h,m,u,v⟩ := o.start_E R
  refine ⟨e,h,?_⟩
  intro x
  by_cases n : x = 0
  · exact ⟨1,one_mem _,by simp [n,Coordinates.A,commutatorElement_def]⟩
  let a := Units.mk0 x n
  obtain ⟨g,w⟩ := S.action a 1
  refine ⟨_,o.preserve_weight R w u,?_⟩
  have f := congrArg (MulAut.conj g) v
  rw [map_commutatorElement,w.a,w.b,map_mul,w.e,Units.val_one,mul_one,mul_one,mul_one,←P.N_unit] at f
  exact f

end Orientation

end QIso.Supplement.Hexagon
