import Supplement.Hexagon.Rotation

/-!
# Two generators for a pinned hexagon

The norm of a generator of the first field units generates
the second field units. This includes a second field with
two elements. The argument only requires the first field to
have more than two elements.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

theorem Axis.orbit (R : Axis K G) {H : Subgroup G} {u : Kˣ} {g : G}
    (gen : ∀ z, z ∈ Submonoid.powers u) (w : g ∈ H)
    (act : ∀ x, MulAut.conj g (R.X x) = R.X (u*x))
    {x : K} (n : x ≠ 0) (m : R.X x ∈ H) (y : K) : R.X y ∈ H := by
  by_cases d : y = 0
  · simp [d]
  obtain ⟨j,t⟩ := (Submonoid.mem_powers_iff _ u).mp (gen (Units.mk0 (y/x) (div_ne_zero d n)))
  have h : R.X ((u:K)^j*x) ∈ H := by
    clear t
    induction j with
    | zero => simpa using m
    | succ j ih =>
      rw [pow_succ',mul_assoc,←act,MulAut.conj_apply]
      exact H.mul_mem (H.mul_mem w ih) (H.inv_mem w)
  rwa [←Units.val_pow_eq_pow_val,t,Units.val_mk0,div_mul_cancel₀ _ n] at h

variable [Algebra F K] [Finite K]

theorem norm_generator {a : Kˣ} (gen : ∀ z, z ∈ Submonoid.powers a) (b : Fˣ) :
    b ∈ Submonoid.powers (norm F a) := by
  obtain ⟨x,rfl⟩ := FiniteField.unitsMap_norm_surjective F K b
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ a).mp (gen x)
  exact (Submonoid.mem_powers_iff _ _).mpr ⟨m,(map_pow (norm F) a m).symm⟩

namespace Pinning
variable (P : Pinning K F G)

theorem full {a : Kˣ} (n : a ≠ 1) (gen : ∀ z, z ∈ Submonoid.powers a)
    {H : Subgroup G} (h : P.first a ∈ H) (g : P.second ∈ H) : H = ⊤ := by
  have t : P.torus a ∈ H := (P.power a) ▸ H.pow_mem h _
  have y : P.right.X 1 ∈ H := by simpa [first] using H.mul_mem (H.inv_mem t) h
  have i : (a : K) ≠ 1 := fun b => n (Units.ext b)
  have j : (1 : K) - ↑(a⁻¹) ≠ 0 :=
    sub_ne_zero.mpr (fun b => n (inv_eq_one.mp (Units.ext b.symm)))
  have r : (↑a : K)*(1-↑(a⁻¹))-(1-↑(a⁻¹)) ≠ 0 := by
    rw [←sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr i) j
  have u := P.left.orbit gen t (P.left_weight (a,1)) r (P.extract a t g)
  have w : P.n ∈ H := by simpa [second] using H.mul_mem (H.inv_mem (u 1)) g
  have s : P.d (a⁻¹,norm F a) ∈ H := by
    rw [←P.rotate,MulAut.conj_apply]
    exact H.mul_mem (H.mul_mem w t) (H.inv_mem w)
  exact P.generate u (P.right.orbit (norm_generator gen) s
    (P.right_weight (a⁻¹,norm F a)) one_ne_zero y) w

include P in
theorem generators (size : 2 < Nat.card K) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨a,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have n : a ≠ 1 := by
    letI : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
    obtain ⟨z,h⟩ := exists_ne (1 : Kˣ)
    obtain ⟨j,rfl⟩ := (Submonoid.mem_powers_iff _ a).mp (gen z)
    rintro rfl
    exact h (one_pow _)
  exact ⟨P.first a,P.second,P.full n gen (subset_closure (Set.mem_insert _ _))
    (subset_closure (Or.inr rfl))⟩

end Pinning

/-- A pinning is additional structure on the group itself.
No order formula is included. -/
def Pinned (T : Type v) [Group T] : Prop :=
  ∃ (L E : Type v) (_ : Field L) (_ : Field E) (_ : Algebra E L)
    (_ : Finite L), 2 < Nat.card L ∧ Nonempty (Pinning L E T)

theorem Pinned.pair (k : Pinned G) : ∃ x y : G, closure {x,y} = ⊤ := by
  obtain ⟨L,E,_,_,_,_,s,⟨P⟩⟩ := k
  exact P.generators s

end QIso.Supplement.Hexagon
