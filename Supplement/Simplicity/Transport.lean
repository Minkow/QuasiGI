import Supplement.Simplicity.Translations

/-!
# Translation transport fixing one vector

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

variable [Finite K] [Finite V] (hi : 9 ≤ finrank K V)
include hi

theorem at_pivot (s : Singular O x) (p : O.B x y = 1) (q : O.B x z = 1)
    (u : O.B x w = 0) (v : O.B z w = O.B y w)
    (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, g w = w ∧ g y = z := by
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
  · change j.symm (f w) = _
    rw [k.fixes u (by rw [O.B.sub_left,v,sub_self])]
    exact (j.symm_apply_eq).mpr (by rw [hj,u,mul_zero,zero_smul,add_zero])
  change j.symm (f y) = _
  exact (j.symm_apply_eq).mpr (by rw [e,hj,q,mul_one])

theorem pivot (u : y ∉ (K ∙ w : Submodule K V)) (v : z ∉ plane K w y)
    (O : Model K V) : ∃ x, Singular O x ∧ O.B x y = 1 ∧ O.B x z = 1 ∧ O.B x w = 0 := by
  let L := plane K w y
  let U := L ⊔ K ∙ z
  have mw : w ∈ L := Submodule.mem_sup_left (mem_span_singleton_self _)
  have my : y ∈ L := Submodule.mem_sup_right (mem_span_singleton_self _)
  obtain ⟨f,t,h⟩ := Recognition.functional u
  obtain ⟨k,r,e⟩ := LinearMap.exists_extend_of_notMem (f.domRestrict L) v 1
  have mx : finrank K U ≤ 3 := (grow L z).trans (Nat.add_le_add_right (plane_size K w y) 1)
  obtain ⟨x,_,i,j,s⟩ := realize O hi U mx 0 k
  have sk (p : V) (m : p ∈ L) : O.B x p = f p :=
    (s p (Submodule.mem_sup_left m)).trans (DFunLike.congr_fun r ⟨p,m⟩)
  exact ⟨x,⟨i.trans (origin O).1,j.trans (origin O).2⟩,(sk y my).trans h,
    (s z (Submodule.mem_sup_right (mem_span_singleton_self _))).trans e,
    (sk w mw).trans (t w (mem_span_singleton_self _))⟩

theorem independent (u : y ∉ (K ∙ w : Submodule K V)) (v : z ∉ plane K w y)
    (l : O.B z w = O.B y w) (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, g w = w ∧ g y = z := by
  obtain ⟨x,s,p,q,r⟩ := pivot hi u v O
  exact at_pivot hi s p q r l b a

theorem match_one (u : y ∉ (K ∙ w : Submodule K V)) (v : z ∉ (K ∙ w : Submodule K V))
    (l : O.B z w = O.B y w) (b : O.B z z = O.B y y) (a : O.q z = O.q y) :
    ∃ g ∈ elementary O, g w = w ∧ g y = z := by
  let U := plane K w y ⊔ K ∙ z
  have h : w = 0 ∨ w ∉ (⊥ : Submodule K V) := by rw [Submodule.mem_bot]; exact em _
  obtain ⟨f,_,t⟩ := boundary_value O h y
  have m : finrank K U ≤ 3 :=
    (grow _ _).trans (Nat.add_le_add_right (plane_size K w y) 1)
  obtain ⟨x,k,p,r,s⟩ := realize O hi U m y f
  have e := (s w (Submodule.mem_sup_left
    (Submodule.mem_sup_left (mem_span_singleton_self w)))).trans t
  have ny : x ∉ plane K w y := fun q => k (Submodule.mem_sup_left q)
  have nz : x ∉ plane K w z := fun q => k
    (sup_le_sup_right (show (K ∙ w : Submodule K V) ≤ plane K w y from le_sup_left) _ q)
  obtain ⟨g,gm,gw,gy⟩ := independent hi u ny e p r
  obtain ⟨j,jm,jw,jz⟩ := independent hi v nz (e.trans l.symm) (p.trans b.symm) (r.trans a.symm)
  refine ⟨j⁻¹*g,(elementary O).mul_mem ((elementary O).inv_mem jm) gm,?_,?_⟩
  · exact j.symm_apply_eq.mpr (gw.trans jw.symm)
  exact j.symm_apply_eq.mpr (gy.trans jz.symm)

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
