import Supplement.PolarPair.Residual
import Supplement.PolarPair.Axes

/-!
# Reading the two directions of a translation

The first vector pairs to one with the pivot and is perpendicular
to the parameter. Subtracting a multiple of it from the second
vector exposes the pivot alone.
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

variable {U : Submodule K V}

theorem Slide.offset (a : Slide O x w t g) (p : x ∈ U) (v : V) :
    g v - v - O.B x v • w ∈ U := by
  rw [a,step,show v + (O.B x v • w + (twist O * O.B w v) • x) + (t * O.B x v) • x -
    v - O.B x v • w = (twist O * O.B w v) • x + (t * O.B x v) • x by abel]
  exact U.add_mem (U.smul_mem _ p) (U.smul_mem _ p)

theorem read_extra (a : Slide O x w t g) (p : x ∈ U)
    {v : V} (n : O.B x v ≠ 0) (m : v ∈ U) (r : g v ∈ U) : w ∈ U := by
  have k := U.sub_mem (U.sub_mem r m) (a.offset p v)
  rw [sub_sub_cancel] at k
  simpa only [inv_smul_smul₀ n] using U.smul_mem (O.B x v)⁻¹ k

theorem Slide.read (s : Slide O x w t g) (m : y ∈ U) (n : z ∈ U)
    (p : O.B x y = 1) (b : O.B w y = 0) (nz : O.B w z ≠ 0)
    (closed : ∀ v ∈ U, g v ∈ U) : x ∈ U ∧ w ∈ U := by
  let l := z - O.B x z • y
  have k : l ∈ U := U.sub_mem n (U.smul_mem _ m)
  have e := U.sub_mem (closed l k) k
  have r : O.B x l = 0 := by unfold l; rw [O.B.sub_right,O.B.scale,p,mul_one,sub_self]
  have v : O.B w l = O.B w z := by
    unfold l
    rw [O.B.sub_right,O.B.scale,b,mul_zero,sub_zero]
  rw [s.perp r,v,add_sub_cancel_left] at e
  have a : twist O * O.B w z ≠ 0 := mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne O)) nz
  have j : x ∈ U := by simpa only [inv_smul_smul₀ a] using U.smul_mem (twist O * O.B w z)⁻¹ e
  exact ⟨j,read_extra s j (p.trans_ne one_ne_zero) m (closed y m)⟩

theorem Slide.detect_anisotropic (s : Slide O x w t g) (m : g ∈ fullGroup O)
    (u : Singular O x) (v : Singular O y) (p : O.B x w = 0)
    (nz : O.B x y ≠ 0) (n : ¬ Singular O w) : O.B y (g y) ≠ 0 := by
  intro e
  have a := (v.image m).add (v.scale (-1)) (by
    rw [O.B.scale,O.B.flip_zero e,mul_zero])
  rw [neg_one_smul,←sub_eq_add_neg,s,step,add_assoc y,add_sub_cancel_left,add_assoc,←add_smul] at a
  let c := twist O * O.B w y + t * O.B x y
  have d := a.add (u.scale (-c)) (by
    rw [O.B.scale,O.B.add_left,O.B.scale_left,O.B.scale_left,O.B.flip_zero p,u.1]
    ring)
  change Singular O (O.B x y • w + c • x + -c • x) at d
  rw [add_assoc,neg_smul,add_neg_cancel,add_zero] at d
  have h := d.scale (O.B x y)⁻¹
  rw [inv_smul_smul₀ nz] at h
  exact n h

end QIso.Supplement.PolarPair
