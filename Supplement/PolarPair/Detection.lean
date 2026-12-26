import Supplement.PolarPair.Values

/-!
# Detecting positive and negative directions

For an anisotropic parameter a displacement with nonzero parameter
coordinate cannot be singular. In the split case use the opposite
endpoint of the fourth pair as a test vector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 3 ≤ n}

namespace Packet
variable (B : Packet C m)
local notation "j₂" => site m 2
local notation "L" => E C j₂
local notation "R" => F C j₂

theorem tail_visible (a : ¬ Singular O B.v) (nz : B.f ≠ 0) :
    O.B L (B.matrix L) ≠ 0 ∧ O.B R (B.matrix R) ≠ 0 := by
  have u := B.clear j₂ (by change 2 < 3; decide)
  have d : O.B (B.a R) R ≠ 0 := by
    have e : O.B L R ≠ 0 := by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O)
    rw [B.fst,step,O.B.flip_zero u.2.1,mul_zero,zero_smul,add_zero,O.B.add_left,O.B.add_left,
      O.B.scale_left,O.B.scale_left,FF,O.B.flip_zero u.2.1,mul_zero,zero_add,zero_add]
    exact mul_ne_zero ((map_ne_zero O.B.σ).mpr (mul_ne_zero nz e)) e
  have n : ¬ Singular O (B.a B.v) := by
    intro s
    have k := s.image ((fullGroup O).inv_mem (inside O B.a_mem))
    exact a (by rwa [show B.a⁻¹ (B.a B.v) = B.v from B.a.symm_apply_apply _] at k)
  have s := (singF C j₂).image (inside O B.a_mem)
  exact ⟨B.slide.detect_anisotropic B.iso s (singE C _) B.orth (B.unit.trans_ne one_ne_zero) n,
    B.slide.detect_anisotropic B.iso s (singF C _) B.orth d n⟩

theorem split_visible {j : Fin n} (r : 3 ≤ j.val) (p : B.u = E C j) (q : B.v = F C j)
    (a : B.f = 0) :
    O.B (E C j) (B.matrix L) ≠ 0 ∧ O.B (F C j) (B.matrix R) ≠ 0 := by
  have k := low_away (m := m) 2 r
  have s : B.a R = R + (-O.s.η) • E C j := by
    rw [B.fst,step,p,a,EF,if_pos rfl,EF,if_neg k.symm,mul_zero,zero_smul,add_zero,zero_mul,
      zero_smul,add_zero]
  have b : O.B (B.a R) R = 0 := by
    rw [s,O.B.add_left,O.B.scale_left,FF,EF,if_neg k.symm,mul_zero,zero_add]
  have t : B.a (E C j) = E C j := B.fst.fixes (EE _ _ _) (by rw [p,EE])
  have x : O.B (E C j) (B.a R) = 0 := by rw [s,O.B.add,O.B.scale,EE,EF,if_neg k.symm,mul_zero,zero_add]
  have y : O.B (E C j) (B.a B.v) ≠ 0 := by
    rw [q,←t,(inside O B.a_mem).1,EF,if_pos rfl]
    exact neg_ne_zero.mpr (eta_ne O)
  constructor
  · rw [B.slide,step,B.unit,B.cross,mul_zero,zero_smul,add_zero,one_smul,O.B.add,O.B.add,
      O.B.scale,x,mul_zero,add_zero,EE,zero_add]
    exact y
  have z : O.B (F C j) (B.a R) ≠ 0 := by
    rw [s,O.B.add,O.B.scale,FF,FE,if_pos rfl,mul_one,zero_add]
    exact neg_ne_zero.mpr (eta_ne O)
  rw [B.slide.perp b,O.B.add,O.B.scale,FF,zero_add]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne O)) B.visible) z

theorem hit : ∃ j : Fin n, 2 ≤ j.val ∧ O.B (E C j) (B.matrix L) ≠ 0 ∧
    O.B (F C j) (B.matrix R) ≠ 0 := by
  rcases B.branch with ⟨_,_,_,_,a,b⟩ | ⟨j,r,p,q,a,_⟩
  · exact ⟨j₂,le_rfl,B.tail_visible a b⟩
  exact ⟨j,by omega,B.split_visible r p q a⟩

end Packet

end QIso.Supplement.PolarPair
