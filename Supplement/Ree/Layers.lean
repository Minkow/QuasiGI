import Supplement.Ree.Scalar
import Supplement.Ree.Group

/-!
# Lifting the first two root coordinates

Work modulo the last coordinate. Above a fixed first coordinate,
taking a quotient subtracts the second coordinates. Dilations
scale the resulting difference by every nonzero square.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
open Equiv Perm Subgroup Ovoid
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

variable {S} {H : Subgroup (group S)} {x b y d : K}

def Lift (H : Subgroup (group S)) (x b : K) := ∃ c, S.chart.U (x,b,c) ∈ H

namespace Lift

theorem zero (H : Subgroup (group S)) : Lift H 0 0 :=
  ⟨0,by change S.chart.U 0 ∈ H; rw [U_zero]; exact H.one_mem⟩

theorem product (l : Lift H x b) (t : Lift H y d) :
    Lift H (y+x) (d+b+y*S.σ x) := by
  obtain ⟨c,k⟩ := l
  obtain ⟨z,m⟩ := t
  have h := H.mul_mem k m
  rw [U_mul,chart_shift] at h
  exact ⟨_,h⟩

theorem difference (l : Lift H x b) (t : Lift H x d) : Lift H 0 (b-d) := by
  obtain ⟨c,k⟩ := l
  obtain ⟨z,m⟩ := t
  have h := H.mul_mem k (H.inv_mem m)
  rw [U_inv,U_mul,chart_opp,chart_shift,shift,opposite] at h
  dsimp only at h
  rw [neg_add_cancel,show (-d+middle S x)+b+(-x)*S.σ x=b-d by unfold middle; ring] at h
  exact ⟨_,h⟩

theorem scale (dil : ∀ a, S.chart.D a ∈ H) (l : Lift H x b) (a : Kˣ) :
    Lift H (a*x) (middle S a*b) := by
  obtain ⟨c,m⟩ := l
  have h := H.mul_mem (H.mul_mem (dil a) m) (H.inv_mem (dil a))
  rw [D_move,chart_stretch] at h
  exact ⟨_,h⟩

theorem squares (dil : ∀ a, S.chart.D a ∈ H) (l : Lift H 0 b) (t : K) :
    Lift H 0 (t^2*b) := by
  by_cases k : t = 0
  · simpa [k] using zero H
  obtain ⟨a,z⟩ := weight_square S k
  simpa [z] using scale dil l a

theorem full (dil : ∀ a, S.chart.D a ∈ H) (l : Lift H 0 b) (n : b ≠ 0) (d : K) :
    Lift H 0 d := by
  let t := d/b
  have r := (squares dil l (t+1)).difference (squares dil l (t-1))
  have e : (t+1)^2*b - (t-1)^2*b = t*b := by
    apply sub_eq_zero.mp
    ring_nf
    simp [three]
  rwa [e,show t*b = d by exact div_mul_cancel₀ d n] at r

theorem first {p : Triple K} (dil : ∀ a, S.chart.D a ∈ H) (k : S.chart.U p ∈ H)
    (n : p.1 ≠ 0) (x : K) : ∃ b, Lift H x b := by
  by_cases z : x = 0
  · subst x; exact ⟨0,zero H⟩
  let a := Units.mk0 (x/p.1) (div_ne_zero z n)
  have l : Lift H p.1 p.2.1 := ⟨p.2.2,k⟩
  have r := scale dil l a
  rw [show (a : K)*p.1 = x from div_mul_cancel₀ _ n] at r
  exact ⟨_,r⟩

theorem all [Finite K] (dil : ∀ a, S.chart.D a ∈ H) (l : ∀ x, ∃ b, Lift H x b)
    (x y : K) : Lift H x y := by
  obtain ⟨t,n⟩ := moves S
  obtain ⟨a,h⟩ := l 1
  obtain ⟨b,k⟩ := l t
  have m := k.product h
  have j := h.product k
  rw [add_comm t] at j
  have z := m.difference j
  have e : a+b+1*S.σ t - (b+a+t*S.σ 1) = S.σ t - t := by rw [map_one]; ring
  rw [e] at z
  obtain ⟨w,r⟩ := l x
  simpa using (full dil z (sub_ne_zero.mpr n) (y-w)).product r

end Lift

end QIso.Supplement.Ree
