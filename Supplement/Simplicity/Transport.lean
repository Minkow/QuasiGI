import Supplement.Simplicity.Pivot

/-!
# Translation transport fixing a subspace

At a common singular direction of pairing one, the difference of
the target and source is the translation parameter. The two norms
force the necessary central correction to be admissible.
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

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
include hi

theorem at_pivot (s : Singular O x) (p : O.B x y = 1) (q : O.B x z = 1)
    (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, (∀ w, O.B x w = 0 → O.B z w = O.B y w → g w = w) ∧ g y = z := by
  have n : x ≠ 0 := fun e => zero_ne_one ((O.B.zero_left y).symm.trans (e ▸ p))
  have l : O.B x (z-y) = 0 := by rw [O.B.sub_right,p,q,sub_self]
  obtain ⟨f,r,t,k⟩ := residual_slide (by omega) s l
  have m : f ∈ elementary O :=
    Subgroup.subset_closure (show f ∈ generators O from ⟨r,x,n,s,z-y,t,l,k⟩)
  let c := twist O * O.B (z-y) y + t
  have e : f y = z + c • x := by
    rw [k,step,p,one_smul,mul_one,←add_assoc,add_sub_cancel,add_assoc,←add_smul]
  have i := inside O r
  have shift_z : shift O x c z = f y := by rw [shift,q,mul_one,e]
  have ok : PolarPair.Admits O c :=
    at_one_vector s (q.trans_ne one_ne_zero)
      (by rw [shift_z,i.1,b]) (by rw [shift_z,i.2,a])
  obtain ⟨j,tj,hj⟩ := long (by omega) s ok
  have jn : j ∈ elementary O := Subgroup.subset_closure
    (show j ∈ generators O from ⟨tj,x,n,s,0,c,O.B.zero_right _,hj.slide⟩)
  refine ⟨j⁻¹*f,(elementary O).mul_mem ((elementary O).inv_mem jn) m,?_,?_⟩
  · intro w u v
    change j.symm (f w) = _
    rw [k.fixes u (by rw [O.B.sub_left,v,sub_self])]
    exact (j.symm_apply_eq).mpr (by rw [hj,u,mul_zero,zero_smul,add_zero])
  change j.symm (f y) = _
  exact (j.symm_apply_eq).mpr (by rw [e,hj,q,mul_one])

variable {U : Submodule K V}

theorem independent (r : Room O U) (u : y ∉ U) (v : z ∉ U ⊔ K ∙ y)
    (l : ∀ w ∈ U, O.B z w = O.B y w) (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, (∀ w ∈ U, g w = w) ∧ g y = z := by
  obtain ⟨x,s,p,q,t⟩ := pivot r u v
  obtain ⟨g,m,k,j⟩ := at_pivot hi s p q b a
  exact ⟨g,m,fun w h => k _ (t w h) (l w h),j⟩

theorem match_space (r : Room O U) (u : y ∉ U) (v : z ∉ U)
    (l : ∀ w ∈ U, O.B z w = O.B y w) (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, (∀ w ∈ U, g w = w) ∧ g y = z := by
  by_cases out : z ∉ U ⊔ K ∙ y
  · exact independent hi r u out l b a
  have inU : z ∈ U ⊔ K ∙ y := not_not.mp out
  obtain ⟨x,k,p,q,s⟩ := realize_with O _ (r y) y (O.B.right y)
  have e (w : V) (m : w ∈ U) : O.B x w = O.B y w := s w (Submodule.mem_sup_left m)
  have nz : x ∉ U ⊔ K ∙ z := by
    have le : (U ⊔ K ∙ z : Submodule K V) ≤ U ⊔ K ∙ y :=
      sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr inU)
    exact fun t => k (le t)
  obtain ⟨g,gm,gw,gy⟩ := independent hi r u k e p q
  obtain ⟨j,jm,jw,jz⟩ := independent hi r v nz (fun w m => (e w m).trans (l w m).symm)
    (p.trans b.symm) (q.trans a.symm)
  refine ⟨j⁻¹*g,(elementary O).mul_mem ((elementary O).inv_mem jm) gm,?_,?_⟩
  · exact fun w m => j.symm_apply_eq.mpr ((gw w m).trans (jw w m).symm)
  exact j.symm_apply_eq.mpr (gy.trans jz.symm)

theorem match_one (u : y ∉ (K ∙ w : Submodule K V)) (v : z ∉ (K ∙ w : Submodule K V))
    (l : O.B z w = O.B y w) (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, g w = w ∧ g y = z := by
  have h (t : V) (m : t ∈ (K ∙ w : Submodule K V)) : O.B z t = O.B y t := by
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp m
    rw [O.B.scale,l,O.B.scale]
  obtain ⟨g,m,k,e⟩ := match_space hi (room O (by have := size_line K w; omega)) u v h b a
  exact ⟨g,m,k w (mem_span_singleton_self _),e⟩

theorem singular (a : y ≠ 0) (b : z ≠ 0) (s : Singular O y) (t : Singular O z) :
    ∃ g ∈ elementary O, g y = z := by
  obtain ⟨g,m,_,h⟩ := match_one (O := O) hi (w := 0) (y := y) (z := z)
    (by rwa [span_zero_singleton,Submodule.mem_bot]) (by rwa [span_zero_singleton,Submodule.mem_bot])
    (by rw [O.B.zero_right,O.B.zero_right]) (t.1.trans s.1.symm) (t.2.trans s.2.symm)
  exact ⟨g,m,h⟩

theorem match_two (f : V ≃ₗ[K] V) (i : f ∈ fullGroup O) (y z : V) :
    ∃ g ∈ elementary O, g y = f y ∧ g z = f z := by
  have first : ∃ g ∈ elementary O, g y = f y := by
    by_cases n : y = 0
    · exact ⟨1,(elementary O).one_mem,by rw [n,map_zero,map_zero]⟩
    have t : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr n
    obtain ⟨g,m,_,h⟩ := match_one (O := O) hi (w := 0) (y := y) (z := f y)
      (by rwa [span_zero_singleton,Submodule.mem_bot]) (by rwa [span_zero_singleton,Submodule.mem_bot])
      (by rw [O.B.zero_right,O.B.zero_right]) (i.1 _ _) (i.2 _)
    exact ⟨g,m,h⟩
  obtain ⟨g,m,h⟩ := first
  by_cases n : z ∈ (K ∙ y : Submodule K V)
  · obtain ⟨c,rfl⟩ := mem_span_singleton.mp n
    exact ⟨g,m,h,by rw [map_smul,h,map_smul]⟩
  have out (l : V ≃ₗ[K] V) : l z ∉ (K ∙ l y : Submodule K V) := by
    intro e
    obtain ⟨c,h⟩ := mem_span_singleton.mp e
    exact n (mem_span_singleton.mpr ⟨c,l.injective ((map_smul l c y).trans h)⟩)
  have j := inside O (contained O m)
  have t := out g
  rw [h] at t
  obtain ⟨a,k,e,d⟩ := match_one (O := O) hi t (out f)
    (by rw [i.1,←h,j.1]) (by rw [i.1,j.1]) (by rw [i.2,j.2])
  exact ⟨a*g,(elementary O).mul_mem k m,(congrArg a h).trans e,d⟩

end QIso.Supplement.Simplicity
