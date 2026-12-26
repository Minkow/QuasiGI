import Supplement.Normalizer.Transport
import Supplement.SmallGeneration

/-!
# Conjugating a displacement plane
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {g : fullGroup O}

theorem plane_image {u v : V} (s : ∀ z, delta g.val z ∈ plane K u v)
    (a : fullGroup O) {W : Submodule K V} (h : a.val u ∈ W) (k : a.val v ∈ W) :
    ∀ z, delta (a*g*a⁻¹).val z ∈ W := by
  intro z
  obtain ⟨t,rfl⟩ := a.val.surjective z
  have e : delta (a*g*a⁻¹).val (a.val t) = a.val (delta g.val t) := by
    change a.val (g.val (a.val.symm (a.val t))) - a.val t = a.val (g.val t-t)
    rw [a.val.symm_apply_apply,map_sub]
  rw [e]
  obtain ⟨x,hx,y,hy,t⟩ := Submodule.mem_sup.mp (s t)
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  rw [←t,map_add,map_smul,map_smul]
  exact W.add_mem (W.smul_mem b h) (W.smul_mem c k)

theorem plane_size [Finite V] (K : Type v) [Field K] [Module K V] (u v : V) :
    finrank K (plane K u v) ≤ 2 := (grow (K ∙ u) v).trans (Nat.add_le_add_right (size_line K u) 1)

end QIso.Supplement.Isometry
