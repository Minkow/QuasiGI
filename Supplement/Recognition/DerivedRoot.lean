import Supplement.SmallRank.Translation

/-!
# Root elements as single commutators

Take a pair with nonzero pairing in the perpendicular of the two
directions. Neither auxiliary vector needs to be singular. Their
slides may carry scalar corrections, which cancel in the commutator.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (hi : 9 ≤ finrank K V) {O : Model K V}
  {x z : V}
include hi in
theorem extend_singular (O : Model K V) (U : Submodule K V) (d : finrank K U ≤ 3) :
    ∃ z, Extends O U z := by
  obtain ⟨z,n,b,q,t⟩ := realize O hi U d 0 0
  exact ⟨z,n,⟨b.trans (origin O).1,q.trans (origin O).2⟩,t⟩

open PolarPair

theorem test_pair (O : Model K V) (U : Submodule K V)
    (d : 2 * finrank K U < finrank K V) :
    ∃ w ∈ perp O.B U, ∃ v ∈ perp O.B U, twist O * O.B v w = 1 := by
  obtain ⟨w,l,n⟩ : ∃ w ∈ perp O.B U, w ∉ U := by
    by_contra! h
    have := Submodule.finrank_mono (show perp O.B U ≤ U from fun _ => h _)
    have := codimension O.B U
    omega
  obtain ⟨r,h,k⟩ : ∃ r ∈ perp O.B U, O.B r w ≠ 0 := by
    by_contra! j
    exact n (double_perp O.B U (fun x t => O.B.flip_zero (j x t)))
  let a := O.B.σ.symm (twist O * O.B r w)⁻¹
  have u : twist O ≠ 0 := left_ne_zero_of_mul_eq_one (cancel O)
  refine ⟨w,l,a • r,(perp O.B U).smul_mem a h,?_⟩
  rw [O.B.scale_left,show O.B.σ a = _ from O.B.σ.apply_symm_apply _,
    mul_left_comm,inv_mul_cancel₀ (mul_ne_zero u k)]

theorem commutator_short {H : Subgroup (V ≃ₗ[K] V)} (sub : H ≤ fullGroup O)
    (slide : ∀ {y w}, Singular O y → O.B y w = 0 → HasSlide H O y w)
    (room : 5 ≤ finrank K V) (s : Singular O x)
    (t : Singular O z) (h : O.B x z = 0) :
    HasShort ⁅H,H⁆ O x z := by
  obtain ⟨w,l,v,m,k⟩ := test_pair O (plane K x z) (by have := plane_size K x z; omega)
  have wx := l x (Submodule.mem_sup_left (mem_span_singleton_self x))
  have wz := l z (Submodule.mem_sup_right (mem_span_singleton_self z))
  have vx := m x (Submodule.mem_sup_left (mem_span_singleton_self x))
  have vz := m z (Submodule.mem_sup_right (mem_span_singleton_self z))
  have xw := O.B.flip_zero wx
  have zw := O.B.flip_zero wz
  obtain ⟨a,i,_,u⟩ := slide t (O.B.flip_zero vz)
  obtain ⟨b,j,d,p⟩ := slide s xw
  have ax := u.fixes (O.B.flip_zero h) vx
  have aw : a w = w + z := by rw [u.perp zw,k,one_smul]
  obtain ⟨r,y⟩ := root s t h
  have f := p.conj (sub i)
  rw [ax,aw] at f
  have g := (show Short O x z r.val from y).slide.mul p s h xw
  rw [zw,mul_zero,zero_add,add_zero,add_comm z w] at g
  have e : a*b*a⁻¹ = r.val*b :=
    LinearEquiv.ext (fun v => (f v).trans (g v).symm)
  have q := Subgroup.commutator_mem_commutator i j
  rw [commutatorElement_def,e,mul_inv_cancel_right] at q
  exact ⟨_,q,y⟩

theorem derived_root (room : 5 ≤ finrank K V) (s : Singular O x)
    (t : Singular O z) (h : O.B x z = 0) :
    ∃ g : Derived O, ∀ v, g.val v = v + step O x z v := by
  obtain ⟨r,l,u⟩ := commutator_short le_rfl (fun a b => SmallRank.translation a b) room s t h
  exact ⟨⟨r,l⟩,u⟩

end QIso.Supplement.Recognition
