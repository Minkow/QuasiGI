import Supplement.PolarPair.Admissible

/-!
# A pivot in an alternating displacement pairing

Normalize a cross pairing to one. If the two displacements
are perpendicular, the short root moves the second vector.
Otherwise a shift along the first displacement opens a
rank-one pivot, without changing any old fixed vector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar Recognition PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y : V} {g : fullGroup O}

def Line (g : V ≃ₗ[K] V) : Prop :=
  ∃ x, ∀ z, delta g z ∈ (K ∙ x : Submodule K V)

def basic (O : Model K V) : Set (fullGroup O) :=
  {g | Line g.val ∨ ∃ x y, x ≠ 0 ∧ Singular O x ∧ Singular O y ∧
    O.B x y = 0 ∧ Short O x y g.val}

def alternating (g : fullGroup O) : Prop := ∀ z, O.B (delta g.val z) z = 0

theorem alternating.singular (a : alternating g) (x : V) : Singular O (delta g.val x) := by
  have h := O.B.flip_zero (a x)
  rw [delta_apply,O.B.sub_right,sub_eq_zero] at h
  have k : O.B (delta g.val x) (g.val x) = 0 := by
    rw [delta_apply,O.B.sub_left,g.property.1,h,sub_self]
  refine ⟨?_,?_⟩
  · rw [delta_apply (g := g.val) x,O.B.sub_right]
    exact (congrArg₂ (· - ·) k (a x)).trans (sub_self _)
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true => exact (denominator_q O m (g.property.2 x).symm).trans k

theorem alternating.cross (a : alternating g) (p : O.B (delta g.val x) y = 1) :
    O.B (g.val y) (delta g.val x) = 1 := by
  have t := a (x+y)
  rw [map_add,O.B.add_left,O.B.add,O.B.add,a x,a y,p,zero_add,add_zero] at t
  rw [delta_apply,O.B.sub_right,g.property.1]
  rw [delta_apply,O.B.sub_left] at t
  exact sub_eq_iff_eq_add.mpr (by linear_combination -t)

theorem alternating.shiftable (a : alternating g) (p : O.B (delta g.val x) y = 1)
    (v : O.B (delta g.val x) (delta g.val y) ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ PolarPair.Admits O t := by
  have j : O.marked = false := by
    cases m : O.marked
    · rfl
    have k := (a.singular (x+y)).2
    rw [map_add,(O.extra m).2.2,(a.singular x).2,(a.singular y).2,zero_add,zero_add] at k
    exact (v k).elim
  have n : 1 + O.s.η ≠ 0 := by
    intro e
    apply v
    apply O.B.flip_zero
    change O.B (g.val y-y) (delta g.val x) = 0
    rw [O.B.sub_left,a.cross p,O.B.swap _ y,p,map_one,mul_one,O.sign,sub_neg_eq_add,e]
  refine ⟨O.s.σ (1+O.s.η),(map_ne_zero _).mpr n,⟨?_,fun m => by rw [m] at j; contradiction⟩⟩
  rw [O.s.invol,map_add,map_one,add_mul,one_mul,cancel,add_comm]

theorem displacement_pair (n : g ≠ 1) :
    ∃ x y, delta g.val x ≠ 0 ∧ g.val y ≠ y ∧ O.B (delta g.val x) y = 1 := by
  obtain ⟨x,h⟩ : ∃ x, delta g.val x ≠ 0 := by
    by_contra! t
    exact n (Subtype.ext (LinearEquiv.ext fun z => sub_eq_zero.mp (t z)))
  obtain ⟨w,d⟩ : ∃ w, O.B (delta g.val x) w ≠ 0 :=
    not_forall.mp fun t => h (O.B.reg _ t)
  have e : O.B (delta g.val x) ((O.B (delta g.val x) w)⁻¹ • w) = 1 := by
    rw [O.B.scale,inv_mul_cancel₀ d]
  exact ⟨x,_,h,fun k => one_ne_zero (e.symm.trans (fixed g.property _ _ k)),e⟩

end QIso.Supplement.Isometry
