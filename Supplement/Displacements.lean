import Supplement.MoveOne

/-!
# The displacement and its orthogonal complement

An isometry fixes the perpendicular of its displacement space
pointwise. Orthogonal displacement spaces imply commutation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {g : V ≃ₗ[K] V}

def delta (g : V ≃ₗ[K] V) : End K V := g.toLinearMap - LinearMap.id

theorem delta_apply (x : V) : delta g x = g x - x := rfl

theorem fixed (h : g ∈ fullGroup O) (x z : V) (e : g z = z) :
    O.B (delta g x) z = 0 := by
  have t := h.1 x z
  rw [e] at t
  rw [delta_apply,O.B.sub_left,t,sub_self]

theorem fixed_of_orth (h : g ∈ fullGroup O) (z : V)
    (e : ∀ x, O.B (delta g x) z = 0) : g z = z := by
  apply sub_eq_zero.mp
  apply O.B.right_reg
  intro t
  obtain ⟨x,rfl⟩ := g.surjective t
  have m := e x
  rw [delta_apply,O.B.sub_left,sub_eq_zero] at m
  rw [O.B.sub_right,h.1 x z,m,sub_self]

def plane (K : Type v) [Field K] [Module K V] (u v : V) : Submodule K V := (K ∙ u) ⊔ (K ∙ v)

def Small (g : V ≃ₗ[K] V) : Prop :=
  ∃ u v : V, ∀ z, delta g z ∈ plane K u v

theorem in_plane (a b : K) (u v : V) : a • u + b • v ∈ plane K u v :=
  Submodule.mem_sup.mpr ⟨_,mem_span_singleton.mpr ⟨a,rfl⟩,_,
    mem_span_singleton.mpr ⟨b,rfl⟩,rfl⟩

def smallSet (O : Model K V) : Set (fullGroup O) := {g | Small g.val}

theorem mem_fixed (g : fullGroup O) (x : V) :
    x ∈ LinearMap.ker (delta g.val) ↔ g.val x = x := by
  rw [LinearMap.mem_ker,delta_apply,sub_eq_zero]

theorem inverse_fixes (r g : fullGroup O) (x : V) :
    (r⁻¹ * g).val x = x ↔ g.val x = r.val x :=
  r.val.symm_apply_eq

theorem commute (g h : fullGroup O)
    (orth : ∀ x y, O.B (delta g.val x) (delta h.val y) = 0) : Commute g h := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have a := fixed_of_orth g.property (delta h.val x) (fun z => orth z x)
  have b := fixed_of_orth h.property (delta g.val x) (fun z => O.B.flip_zero (orth x z))
  rw [delta_apply,map_sub] at a b
  change g.val (h.val x) = h.val (g.val x)
  rw [sub_eq_iff_eq_add.mp a,sub_eq_iff_eq_add.mp b]
  abel

end QIso.Supplement.Isometry
