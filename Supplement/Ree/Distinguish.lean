import Supplement.Ree.AxisCover

/-!
# Distinguishing the two axes

On the last axis the determinant of every Gram matrix of size
two vanishes. On the middle axis a nonfixed parameter gives a
nonzero determinant. Thus similarities cannot exchange the axes.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

theorem y_norm (x : K) : norm S (Y x) = x * S.σ x := by simp [norm,u,Y]
theorem z_norm (x : K) : norm S (Z x) = x^2 := by simp [norm,Z]
theorem yy (x y : K) : form S (Y x) (Y y) = x*S.σ y + S.σ x*y := by rw [form_y]; simp [u,Y]
theorem zz (x y : K) : form S (Z x) (Z y) = 2*x*y := by simp [form,Z]

namespace Scales
variable {S} {f : Perm (Triple K)} {d : K} (s : Scales S f d) [Finite K]
include s

theorem no_exchange (h : ∀ t, ∃ y, f (Y t) = Z y) : False := by
  obtain ⟨x,n⟩ := moves S
  obtain ⟨a,m⟩ := h 1
  obtain ⟨b,k⟩ := h x
  have e := s.polar (Y 1) (Y x)
  rw [m,k,zz,yy,map_one,one_mul,one_mul] at e
  have r := s.size (Y 1)
  rw [m,z_norm,y_norm,map_one,one_mul,mul_one] at r
  have t := s.size (Y x)
  rw [k,z_norm,y_norm] at t
  have w : d^2 * (S.σ x - x)^2 = 0 := by
    calc
      _ = (d*(S.σ x + x))^2 - 4*d*(d*(x*S.σ x)) := by ring
      _ = 0 := by rw [←e,←t,←r]; ring
  exact mul_ne_zero (pow_ne_zero _ s.nonzero) (pow_ne_zero _ (sub_ne_zero.mpr n)) w

theorem middle_axis (t : K) : f (Y t) = Y (f (Y t)).2.1 := by
  have h := s.line (axis_y S)
  have r (a : K) : (f (Y a)).1 = 0 := h.axis a
  rcases h.axes with b|c
  · exact (s.no_exchange (fun a => ⟨(f (Y a)).2.2,Prod.ext (r a) (Prod.ext (b a) rfl)⟩)).elim
  exact Prod.ext (r t) (Prod.ext rfl (c t))

theorem onto (y : K) : ∃ t, f (Y t) = Y y := by
  let z (t : K) := (f (Y t)).2.1
  have i : Function.Injective z := by
    intro x y e
    have k : f (Y x) = f (Y y) := (s.middle_axis x).trans
      ((congrArg Y e).trans (s.middle_axis y).symm)
    exact congrArg (fun p => p.2.1) (f.injective k)
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective i y
  exact ⟨x,s.middle_axis x⟩

theorem column {p q : Triple K} (a : p.2.1 = q.2.1) (b : u S p = u S q) :
    (f p).2.1 = (f q).2.1 ∧ u S (f p) = u S (f q) := by
  apply coefficients S
  intro t
  rw [←form_y,←form_y]
  obtain ⟨z,k⟩ := s.onto t
  rw [←k,s.polar,s.polar,form_y,form_y,a,b]

theorem last_axis (x : K) : f (Z x) = Z (f (Z x)).2.2 := by
  have a : (f (Z x)).1 = 0 := (s.line (axis_z S)).axis x
  have k : f 0 = 0 := (norm_eq_zero S).mp (by rw [s.size,norm_zero,mul_zero])
  have c := (s.column (p := Z x) (q := 0) rfl (by simp [Z,u])).1
  rw [k,Prod.snd_zero,Prod.fst_zero] at c
  exact Prod.ext a (Prod.ext c rfl)

end Scales

end QIso.Supplement.Ree
