import Supplement.AffinePolar.Coordinates

/-!
# Mixed incidences

A semilinear map on singular points takes the entire perpendicular
hyperplane at each such point to its counterpart. Testing only
singular pairs suffices, because these generate the hyperplane.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

variable {e : PolarPoint O ≃ PolarPoint D} {A : Coordinates K V K W}

structure Models (e : PolarPoint O ≃ PolarPoint D) (A : Coordinates K V K W) : Prop where
  col : Collineation e
  act : ∀ x, x ≠ 0 → Singular O x → Link e x (A.e x)

theorem Models.symm (h : Models e A) : Models e.symm A.symm := by
  refine ⟨h.col.symm,fun y n s => ?_⟩
  obtain ⟨x,t⟩ := lift e.symm n s
  obtain ⟨c,b,i⟩ := t.symm.same (h.act _ t.nr t.target)
  have p : A.symm.e y = A.symm.field c • x := by
    rw [i,A.symm.scale]
    show _ • A.e.symm (A.e x) = _
    rw [A.e.symm_apply_apply]
  rw [p]
  exact t.right ((map_ne_zero A.symm.field).mpr b)

theorem Models.singular (h : Models e A) (s : Singular O x) : Singular D (A.e x) := by
  by_cases n : x = 0
  · rw [n,map_zero]
    exact origin _
  exact (h.act x n s).target

variable [Finite K] [Finite V]

theorem Models.perp (h : Models e A) (hi : 5 ≤ finrank K V)
    (s : Singular O x) (v : O.B x y = 0) : D.B (A.e x) (A.e y) = 0 := by
  let U : Submodule K V := {
    carrier := {z | D.B (A.e x) (A.e z) = 0}
    zero_mem' := by change D.B _ (A.e 0) = 0; rw [map_zero,D.B.zero_right]
    add_mem' := by
      intro u w b c
      change D.B _ (A.e (u+w)) = 0
      rw [map_add,D.B.add,b,c,zero_add]
    smul_mem' := by
      intro c w l
      change D.B _ (A.e (c • w)) = 0
      rw [A.scale,D.B.scale,l,mul_zero] }
  refine perp_span hi U (fun z a b => ?_) v
  change D.B (A.e x) (A.e z) = 0
  by_cases m : x = 0
  · rw [m,map_zero,D.B.zero_left]
  by_cases n : z = 0
  · rw [n,map_zero,D.B.zero_right]
  exact ((h.act _ m s).orth (h.act _ n a) h.col).mp b

theorem Models.rays [Finite W] (h : Models e A) (hi : 5 ≤ finrank K V)
    (lo : 5 ≤ finrank K W) : Rays O D A.e := by
  refine ⟨fun x _ c => ⟨A.field.symm c,by rw [A.scale,A.field.apply_symm_apply]⟩,
    fun x s y => ⟨h.perp hi s,fun t => ?_⟩⟩
  have m := h.symm.perp lo (h.singular s) t
  change O.B (A.e.symm (A.e x)) (A.e.symm (A.e y)) = 0 at m
  rwa [A.e.symm_apply_apply,A.e.symm_apply_apply] at m

end QIso.Supplement.AffinePolar
