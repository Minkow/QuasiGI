import Supplement.Mirror.Recover

/-!
# Perpendicular axes of common length

A coordinate check on the axes and the two endpoints suffices
to compare linear actions on the whole space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

open Sesqui
variable {n : ℕ} {B : Form K V} {z : Fin n → V}

structure Axes (B : Form K V) (z : Fin n → V) (a : K) : Prop where
  nz : a ≠ 0
  diag : ∀ i, B (z i) (z i) = a
  orth : ∀ {i j}, i ≠ j → B (z i) (z j) = 0

theorem Axes.independent (p : Axes B z a) : LinearIndependent K z := by
  rw [Fintype.linearIndependent_iff]
  intro g e i
  have h := congrArg (B.right (z i)) e
  rw [map_sum,map_zero,Finset.sum_eq_single i] at h
  · change B (z i) (g i • z i) = 0 at h
    rw [B.scale,p.diag] at h
    exact (mul_eq_zero.mp h).resolve_right p.nz
  · intro j _ m
    change B (z i) (g j • z j) = 0
    rw [B.scale,p.orth m.symm,mul_zero]
  · intro d
    exact (d (Finset.mem_univ _)).elim

variable {z : Fin n → P.part.rest}

theorem Axes.covers [NeZero n] (p : Axes P.residual.B z a)
    (d : finrank K P.part.rest = n) {U : Submodule K V}
    (m : ∀ i, (z i).val ∈ U) (x : P.part.rest) : x.val ∈ U := by
  have u : Submodule.span K (Set.range z) ≤ U.comap P.part.rest.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact m i
  rw [p.independent.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,d])] at u
  exact u (show x ∈ (⊤ : Submodule K P.part.rest) from trivial)

theorem Axes.ext [NeZero n] (p : Axes P.residual.B z a)
    (d : finrank K P.part.rest = n)
    (u : g P.u = h P.u) (v : g P.v = h P.v)
    (e : ∀ i, g (z i).val = h (z i).val) : g = h := by
  let U := LinearMap.ker (g.toLinearMap - h.toLinearMap)
  have s (w : V) : w ∈ U ↔ g w = h w := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  ext x
  obtain ⟨⟨⟨a,b⟩,w⟩,rfl⟩ := P.part.split.surjective x
  rw [P.part.apply]
  change g (a • P.u + b • P.v + w.val) = h (a • P.u + b • P.v + w.val)
  have r := (s _).mp (p.covers d (U := U) (fun i => (s _).mpr (e i)) w)
  rw [map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,u,v,r]

end QIso.Supplement.Mirror
