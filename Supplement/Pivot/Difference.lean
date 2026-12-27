import Supplement.SmallRank.Dilation
import Supplement.PolarPair.Growth

/-!
# Recovering a translation by two differences

Write the second generator as a translation followed by a change
of coordinates. Its conjugate of the first generator may have a
nontrivial linear part. A second difference cancels that part when
the two linear actions commute.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Pivot
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y w u v' : V} {t d c : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

section
variable {G : Type v} [Group G] {a b k : G}

def diff (a b : G) := a * (b*a*b⁻¹)⁻¹

theorem expand (a b k : G) :
    (a*k)*b*(a*k)⁻¹ = diff a (k*b*k⁻¹) * (k*b*k⁻¹) := by
  simp only [diff,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one]

theorem reduce (a : G) (m : Commute b k) : diff (a*k) b = diff a b := by
  have e : b*(a*k)*b⁻¹ = (b*a*b⁻¹)*k := by
    rw [←mul_assoc b a k,mul_assoc (b*a),←m.inv_left.eq,←mul_assoc]
  unfold diff
  rw [e,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]

theorem inside_diff {A : Subgroup G} (h : b ∈ A) (n : a*k ∈ A)
    (m : Commute b (k*b*k⁻¹)) : diff (diff a (k*b*k⁻¹)) b ∈ A := by
  rw [←reduce _ m,←expand]
  have v := A.mul_mem (A.mul_mem n h) (A.inv_mem n)
  exact A.mul_mem v (A.inv_mem (A.mul_mem (A.mul_mem h v) (A.inv_mem h)))

end

variable [Finite V]

theorem difference (s : Singular O x) (p : O.B x w = 0) (l : Slide O x w t g)
    (i : h ∈ fullGroup O) (r : h x = x) :
    ∃ b, Slide O x (w - h w) b (diff g h) := by
  have a := l.conj i
  rw [r] at a
  have q : O.B x (h w) = 0 := by rw [←r,i.1,p]
  exact SmallRank.divide s (by rw [O.B.sub_right,p,q,sub_zero]) q
    (by rw [sub_add_cancel]; exact l) a

theorem twice (s : Singular O x) (p : O.B x w = 0) (l : Slide O x w t g)
    (i : h ∈ fullGroup O) (r : h x = x) (u : f ∈ fullGroup O) (a : f x = x)
    (v : h ∈ H) (b : g*j ∈ H) (e : j*h*j⁻¹ = f) (m : Commute h f) :
    HasSlide H O x ((w-f w)-h (w-f w)) := by
  have q : O.B x (f w) = 0 := by rw [←a,u.1,p]
  obtain ⟨d,k⟩ := difference s p l u a
  have y : diff (diff g f) h ∈ H := by
    rw [←e] at m ⊢
    exact inside_diff v b m
  exact ⟨_,y,difference s (by rw [O.B.sub_right,p,q,sub_zero]) k i r⟩

end QIso.Supplement.Pivot
