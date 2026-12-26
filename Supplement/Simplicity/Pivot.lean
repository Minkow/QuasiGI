import Supplement.Simplicity.Translations

/-!
# A singular pivot with a fixed subspace

Take a spare hyperbolic pair perpendicular to the constraints. If
either vector of a spare pair sees the remaining direction, rescale
it. Otherwise use that very pair to correct the norm for all three
constraints.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Module Submodule Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

variable [Finite V] {U : Submodule K V}

theorem seeing (O : Model K V) (W : Submodule K V)
    (pair : ∃ P : Pair O, P.u ∈ perp O.B W ∧ P.v ∈ perp O.B W)
    (f : Dual K V) (zero : ∀ r ∈ W, f r = 0) (one : f y = 1) :
    ∃ x, Singular O x ∧ x ∈ perp O.B W ∧ O.B x y = 1 := by
  obtain ⟨P,l,k⟩ := pair
  have scale (x : V) (s : Singular O x) (m : x ∈ perp O.B W) (n : O.B x y ≠ 0) :
      ∃ z, Singular O z ∧ z ∈ perp O.B W ∧ O.B z y = 1 := by
    let c := O.s.σ (O.B x y)⁻¹
    refine ⟨c • x,s.scale c,(perp O.B W).smul_mem c m,?_⟩
    rw [O.B.scale_left,O.twist,show O.s.σ c = (O.B x y)⁻¹ from O.s.invol _,inv_mul_cancel₀ n]
  by_cases a : O.B P.u y = 0
  · by_cases b : O.B P.v y = 0
    · let U := W ⊔ K ∙ y
      have ext (v : V) (m : v ∈ perp O.B W) (h : O.B v y = 0) : v ∈ perp O.B U := by
        intro t ht
        obtain ⟨r,p,u,q,rfl⟩ := Submodule.mem_sup.mp ht
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp q
        rw [O.B.add,m _ p,O.B.scale,h,mul_zero,zero_add]
      obtain ⟨x,_,d,e,h⟩ := realize_with O U ⟨P,ext _ l a,ext _ k b⟩ 0 f
      exact ⟨x,⟨d.trans (origin O).1,e.trans (origin O).2⟩,
        fun v m => (h v (Submodule.mem_sup_left m)).trans (zero v m),
        (h y (Submodule.mem_sup_right (mem_span_singleton_self _))).trans one⟩
    exact scale _ ⟨P.vv,P.qv⟩ k b
  exact scale _ ⟨P.uu,P.qu⟩ l a

/-- One extra direction is allowed beyond the fixed subspace. -/
def Room (O : Model K V) (U : Submodule K V) :=
  ∀ t : V, ∃ P : Pair O, P.u ∈ perp O.B (U ⊔ K ∙ t) ∧ P.v ∈ perp O.B (U ⊔ K ∙ t)

theorem room [Finite K] (O : Model K V) (d : 2 * finrank K U + 5 ≤ finrank K V) :
    Room O U :=
  fun t => spare O _ (by have := grow U t; omega)

theorem pivot (r : Room O U) (u : y ∉ U) (v : z ∉ U ⊔ K ∙ y) :
    ∃ x, Singular O x ∧ O.B x y = 1 ∧ O.B x z = 1 ∧ x ∈ perp O.B U := by
  let L := U ⊔ K ∙ y
  let W := U ⊔ K ∙ (z-y)
  obtain ⟨f,t,h⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) u 1
  obtain ⟨k,s,e⟩ := LinearMap.exists_extend_of_notMem (f.domRestrict L) v 1
  have a : k y = 1 := (DFunLike.congr_fun s
    ⟨_,Submodule.mem_sup_right (mem_span_singleton_self _)⟩).trans h
  have b (w : V) (i : w ∈ U) : k w = 0 := (DFunLike.congr_fun s
    ⟨_,Submodule.mem_sup_left i⟩).trans (DFunLike.congr_fun t ⟨w,i⟩)
  have d : ∀ p ∈ W, k p = 0 := by
    intro p hp
    obtain ⟨i,m,j,n,rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp n
    rw [map_add,map_smul,map_sub,e,a,b _ m,sub_self,smul_zero,zero_add]
  obtain ⟨x,g,p,q⟩ := seeing O W (r _) k d a
  have l := p (z-y) (Submodule.mem_sup_right (mem_span_singleton_self _))
  rw [O.B.sub_right,q,sub_eq_zero] at l
  exact ⟨x,g,q,l,fun _ m => p _ (Submodule.mem_sup_left m)⟩

end QIso.Supplement.Simplicity
