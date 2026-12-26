import Supplement.PolarPair.Point

/-!
# Reaching all singular directions from a hyperbolic pair

An opposite point can be matched after rescaling. A point orthogonal
to both endpoints is first moved off one perpendicular hyperplane.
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

theorem FullAt.opposite (a : FullAt H O x) (b : FullAt H O z)
    (sub : H ≤ fullGroup O) (p : O.B x z ≠ 0) (n : O.B x y ≠ 0)
    (s : Singular O y) : ∃ c : K, c ≠ 0 ∧ FullAt H O (c • y) := by
  let c := O.B x z / O.B x y
  have nz : c ≠ 0 := div_ne_zero p n
  have m : O.B x (c • y) = O.B x z := by rw [O.B.scale,div_mul_cancel₀ _ n]
  obtain ⟨g,h,e⟩ := a.move sub b.sing (s.scale c) p m
  have t := b.conj h (sub h)
  rw [e] at t
  exact ⟨c,nz,t⟩

theorem FullAt.escape (a : FullAt H O x) (p : O.B x z ≠ 0) (n : y ≠ 0)
    (l : O.B x y = 0) (r : O.B z y = 0) : ∃ g ∈ H, O.B z (g y) ≠ 0 := by
  obtain ⟨u,b⟩ := O.unit n
  let v := u - (O.B x u / O.B x z) • z
  have m : O.B x v = 0 := by unfold v; rw [O.B.sub_right,O.B.scale,div_mul_cancel₀ _ p,sub_self]
  have q : O.B v y = 1 := by unfold v; rw [O.B.sub_left,O.B.scale_left,r,mul_zero,sub_zero,b]
  obtain ⟨g,h,t,s⟩ := available (a.all v m)
  refine ⟨g,h,?_⟩
  rw [s.perp l,q,mul_one,O.B.add,r,zero_add,O.B.scale]
  have nz : twist O ≠ 0 := fun k => by
    have d := cancel O
    rw [k,zero_mul] at d
    exact zero_ne_one d
  exact mul_ne_zero nz (fun d => p (O.B.flip_zero d))

theorem everywhere (a : FullAt H O x) (b : FullAt H O z)
    (sub : H ≤ fullGroup O) (p : O.B x z ≠ 0) (n : y ≠ 0)
    (s : Singular O y) : ∃ c : K, c ≠ 0 ∧ FullAt H O (c • y) := by
  have p' : O.B z x ≠ 0 := fun d => p (O.B.flip_zero d)
  by_cases l : O.B x y = 0
  · by_cases r : O.B z y = 0
    · obtain ⟨g,m,h⟩ := a.escape p n l r
      obtain ⟨c,nc,t⟩ := b.opposite a sub p' h (s.image (sub m))
      have d := t.conj (H.inv_mem m) (sub (H.inv_mem m))
      change FullAt H O (g.symm (c • g y)) at d
      rw [map_smul,g.symm_apply_apply] at d
      exact ⟨c,nc,d⟩
    exact b.opposite a sub p' r s
  exact a.opposite b sub p l s

end QIso.Supplement.PolarPair
