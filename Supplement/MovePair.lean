import Supplement.Normalizer.Transport
import Supplement.SmallGeneration

/-!
# Moving two vectors off a prescribed subspace

First construct each target vector with the prescribed boundary values.
The resulting product of rank-one changes also transports the
displacement plane of any small generator.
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

variable (O : Model K V) {U : Submodule K V}

theorem boundary_value {w : V} (h : w = 0 ∨ w ∉ U) (z : V) :
    ∃ f : Dual K V, (∀ t ∈ U, f t = 0) ∧ f w = O.B z w := by
  rcases h with rfl|e
  · exact ⟨0,fun _ _ => rfl,by simp⟩
  obtain ⟨f,a,b⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) e (O.B z w)
  exact ⟨f,fun t m => DFunLike.congr_fun a ⟨t,m⟩,b⟩

variable [Finite V] [Finite K] (hi : 9 ≤ finrank K V) (cap : 2 * finrank K U + 5 ≤ finrank K V)
include hi cap

theorem relocate {w x : V} (hw : w = 0 ∨ w ∉ U) (ne : x ∉ (K ∙ w : Submodule K V)) :
    ∃ g : fullGroup O, g ∈ steps O ∧ g.val w = w ∧ g.val x ∈ perp O.B U ∧ g.val x ∉ U := by
  let W : Submodule K V := K ∙ w
  let T : Submodule K V := U ⊔ W
  have t : finrank K T ≤ finrank K U + 1 := grow U w
  obtain ⟨f,fu,fw⟩ := boundary_value O hw x
  obtain ⟨r,out,b,q,e⟩ := realize_in O T (by omega) x f
  have nr : r ∉ W := fun h => out (Submodule.mem_sup_right h)
  have m : w ∈ W := mem_span_singleton_self _
  have rw' : O.B r w = O.B x w := (e w (Submodule.mem_sup_right m)).trans fw
  have same (z : V) (h : z ∈ W) : O.B r z = O.B x z := by
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    rw [O.B.scale,O.B.scale,rw']
  obtain ⟨g,hg,k,hit⟩ := match_steps O (W := W)
    (by have : finrank K W ≤ 1 := size_line K w; omega) ne nr b q same
  refine ⟨g,hg,k w m,?_⟩
  rw [hit]
  exact ⟨fun y hy => (e _ (Submodule.mem_sup_left hy)).trans (fu _ hy),
    fun h => out (Submodule.mem_sup_left h)⟩

theorem relocate_steps (x y : V) :
    ∃ g : fullGroup O, g ∈ steps O ∧ g.val x ∈ perp O.B U ∧ g.val y ∈ perp O.B U := by
  have first (v : V) :
      ∃ g : fullGroup O, g ∈ steps O ∧ g.val v ∈ perp O.B U ∧ (g.val v = 0 ∨ g.val v ∉ U) := by
    by_cases z : v = 0
    · subst v
      exact ⟨1,(steps O).one_mem,(perp O.B U).zero_mem,Or.inl rfl⟩
    have ne : v ∉ (K ∙ (0 : V) : Submodule K V) := by rwa [span_zero_singleton,mem_bot]
    obtain ⟨g,m,_,t,a⟩ := relocate O hi cap (Or.inl rfl) ne
    exact ⟨g,m,t,Or.inr a⟩
  obtain ⟨g,m,t,a⟩ := first x
  by_cases e : g.val y ∈ (K ∙ g.val x : Submodule K V)
  · obtain ⟨c,h⟩ := mem_span_singleton.mp e
    exact ⟨g,m,t,h ▸ (perp O.B U).smul_mem c t⟩
  obtain ⟨k,hk,fix,h,_⟩ := relocate O hi cap a e
  exact ⟨k*g,(steps O).mul_mem hk m,show k.val (g.val x) ∈ _ from fix.symm ▸ t,h⟩

theorem relocate_two (x y : V) :
    ∃ g ∈ fullGroup O, g x ∈ perp O.B U ∧ g y ∈ perp O.B U := by
  obtain ⟨g,_,p,q⟩ := relocate_steps O hi cap x y
  exact ⟨g.val,g.property,p,q⟩

end QIso.Supplement.Isometry
