import Supplement.OvoidPanel.Extract

/-!
# Filling both positive root groups

The first orbit uses a nontrivial unit. Reversing the recovered
torus by the product of the two reflections gives every first
coroot. This varies the leading Suzuki coordinate, and squaring
recovers the second one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Octagon
open Subgroup Hexagon Ovoid Suzuki
universe u v w

variable {F G : Type v} [Field F] [CharP F 2] [Group G] {S : Twist F}

namespace Link
variable (P : Link S G)
variable [Finite F] {H : Subgroup G}

theorem linear (t : ∀ a, P.oneSide a ∈ H) (g : P.second ∈ H) :
    P.A.pos ≤ H := by
  obtain ⟨a,n⟩ := Suzuki.unit_ne S
  let u : F := (a : F)*(1-↑(a⁻¹))-(1-↑(a⁻¹))
  have h : P.A.X u ∈ H := P.extract (t a) g
  have j : u ≠ 0 := by
    unfold u
    rw [←sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (fun e => n (Units.ext e)))
      (sub_ne_zero.mpr (fun e => n (inv_eq_one.mp (Units.ext e.symm))))
  rintro _ ⟨x,rfl⟩
  by_cases z : x = 0
  · rw [z,P.A.zero]
    exact H.one_mem
  let b := Units.mk0 (x/u) (div_ne_zero z j)
  have v := H.mul_mem (H.mul_mem (t b) h) (H.inv_mem (t b))
  rwa [←MulAut.conj_apply,(P.acts b).pos,show (b : F)*u = x from div_mul_cancel₀ _ j] at v

theorem other (t : ∀ a, P.oneSide a ∈ H) (w : P.n ∈ H) (m : P.B.X (1,0) ∈ H) :
    P.B.pos ≤ H := by
  have e (a : Fˣ) : P.A.scale a⁻¹ ∈ H := by
    have k := H.mul_mem (H.mul_mem w (t a)) (H.inv_mem w)
    rwa [←MulAut.conj_apply,P.rotated,H.mul_mem_cancel_right (t a)] at k
  have f (x : F) : ∃ y, S.chart.U (x,y) ∈ H.comap P.B.j := by
    by_cases z : x = 0
    · refine ⟨0,?_⟩
      rw [z,show ((0,0) : F × F) = 0 from rfl,U_zero]
      exact one_mem _
    let a := Units.mk0 x z
    have k := H.mul_mem (H.mul_mem (e a) m) (H.inv_mem (e a))
    rw [←MulAut.conj_apply,(P.second_weight a).pos,Suzuki.stretch,mul_one,mul_zero] at k
    exact ⟨0,k⟩
  intro x k
  obtain ⟨p,rfl⟩ := P.B.member k
  exact Suzuki.fill f p

theorem recover_roots {b : Fˣ} (k : ∀ a, a ∈ Submonoid.powers (b^4))
    (f : P.first b ∈ H) (g : P.second ∈ H) :
    P.A.pos ≤ H ∧ P.B.pos ≤ H ∧ P.n ∈ H := by
  obtain ⟨t,m⟩ := P.separate k f
  have d := P.linear t g
  have w : P.n ∈ H := by
    simpa only [second,inv_mul_cancel_left] using H.mul_mem (H.inv_mem (d (P.A.X_mem 1))) g
  exact ⟨d,P.other t w m,w⟩

end Link

end QIso.Supplement.Octagon
