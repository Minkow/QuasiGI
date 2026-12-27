import Supplement.BinaryFour.Offsets

/-!
# The affine actions on the six letters

An isometry induces a permutation when it agrees with that
permutation up to a common translation. Uniqueness of the
permutation gives a representation of the subgroup of all such
isometries.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryFour
open Module Submodule Polar Isometry FullDegree Recognition
open Equiv
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {D : Model K V} {x y z : V}

variable (P : Pair O) (R : Pair P.residual)

def Lifts (g : fullGroup O) (f : Perm (Letters K)) :=
  ∃ t : V, ∀ i, g.val (point P R i) = point P R (f i) + t

variable {P R} {g k : fullGroup O} {f h : Perm (Letters K)}

theorem Lifts.unique (a : Lifts P R g f) (b : Lifts P R g h) : f = h := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  have r : f*h⁻¹ = 1 := by
    apply no_shift P R _ (t := t-s)
    intro i
    have e := (u (h.symm i)).symm.trans (v (h.symm i))
    rw [h.apply_symm_apply] at e
    change point P R (f (h.symm i)) = _
    rw [←add_sub_assoc]
    exact eq_sub_iff_add_eq.mpr e
  exact mul_inv_eq_one.mp r

theorem Lifts.mul (a : Lifts P R g f) (b : Lifts P R k h) : Lifts P R (g*k) (f*h) := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  refine ⟨s + g.val t,fun i => ?_⟩
  change g.val (k.val (point P R i)) = point P R (f (h i)) + _
  rw [v,map_add,u,add_assoc]

theorem Lifts.inv (a : Lifts P R g f) : Lifts P R g⁻¹ f⁻¹ := by
  obtain ⟨s,u⟩ := a
  refine ⟨-g.val.symm s,fun i => ?_⟩
  change g.val.symm (point P R i) = point P R (f.symm i) + _
  apply g.val.symm_apply_eq.mpr
  rw [map_add,u,f.apply_symm_apply,map_neg,g.val.apply_symm_apply,add_neg_cancel_right]

variable (P R)

theorem identity : Lifts P R 1 1 := ⟨0,fun _ => (add_zero _).symm⟩

def group : Subgroup (fullGroup O) where
  carrier := {g | ∃ f, Lifts P R g f}
  one_mem' := ⟨1,identity P R⟩
  mul_mem' := by rintro a b ⟨_,u⟩ ⟨_,v⟩; exact ⟨_,u.mul v⟩
  inv_mem' := by rintro a ⟨_,u⟩; exact ⟨_,u.inv⟩

theorem all (g : group P R) : ∃ f, Lifts P R g.val f := g.property

def act : group P R →* Perm (Letters K) := by
  let F (g : group P R) := (all P R g).choose
  have p (g : group P R) : Lifts P R g.val (F g) := (all P R g).choose_spec
  exact {
    toFun := F
    map_one' := (p 1).unique (identity P R)
    map_mul' g k := (p _).unique ((p g).mul (p k)) }

theorem acts (g : group P R) : Lifts P R g.val (act P R g) :=
  (all P R g).choose_spec

end QIso.Supplement.BinaryFour
