import Supplement.Realization.Combinations

/-!
# A common perpendicular to two hyperbolic pairs

When both diagonals of a quadrangle have nonzero pairing,
their four-space is regular. This is the only four-dimensional
constraint in the comparison of normalizations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z r : V} {U : Submodule K V}

theorem plane_zero {v : V} (s : Singular O x) (t : Singular O y)
    (b : O.B x y ≠ 0) (m : v ∈ plane K x y) (i : O.B x v = 0) (j : O.B y v = 0) : v = 0 := by
  obtain ⟨u,p,w,q,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp p
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp q
  rw [O.B.add,O.B.scale,O.B.scale,s.1,mul_zero,zero_add] at i
  rw [O.B.add,O.B.scale,O.B.scale,t.1,mul_zero,add_zero] at j
  rw [(mul_eq_zero.mp i).resolve_right b,(mul_eq_zero.mp j).resolve_right
    (mt O.B.flip_zero b),zero_smul,zero_smul,add_zero]

theorem rectangle_radical (s : Singular O x) (t : Singular O y)
    (h : Singular O z) (j : Singular O r)
    (a : O.B x z = 0) (b : O.B x r = 0) (c : O.B y z = 0) (d : O.B y r = 0)
    (p : O.B x y ≠ 0) (q : O.B z r ≠ 0) :
    let L := plane K x y ⊔ plane K z r
    (perp O.B L ⊓ L : Submodule K V) = ⊥ := by
  intro L
  apply bot_unique
  rintro v ⟨e,m⟩
  have k := O.B.flip_zero (e x (Submodule.mem_sup_left (plane_L K _ _)))
  have l := O.B.flip_zero (e y (Submodule.mem_sup_left (plane_R K _ _)))
  have f := O.B.flip_zero (e z (Submodule.mem_sup_right (plane_L K _ _)))
  have g := O.B.flip_zero (e r (Submodule.mem_sup_right (plane_R K _ _)))
  obtain ⟨u,i,w,o,rfl⟩ := Submodule.mem_sup.mp m
  rw [O.B.add,perp_plane a b _ o,add_zero] at k
  rw [O.B.add,perp_plane c d _ o,add_zero] at l
  rw [plane_zero s t p i k l,zero_add] at f g ⊢
  rw [Submodule.mem_bot]
  exact plane_zero h j q o f g

theorem room [Finite V] [Finite K] (O : Model K V)
    (d : finrank K U + finrank K (perp O.B U ⊓ U : Submodule K V) + 3 ≤ finrank K V) :
    ∃ z ∉ U, Singular O z ∧ ∀ v ∈ U, O.B z v = 0 := by
  obtain ⟨P,p,q⟩ := spare_of_radical O U d
  exact ⟨P.u,fun n => one_ne_zero (P.vu.symm.trans (q _ n)),⟨P.uu,P.qu⟩,p⟩

end QIso.Supplement.Realization
