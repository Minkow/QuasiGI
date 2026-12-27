import Supplement.Recognition.Frames
import Supplement.Simplicity.Transport

/-!
# The orbit of the next singular vector

An isometry fixing the old subspace need not lie in the derived
group. Instead use translations that fix this subspace pointwise.
One extra direction fits in dimension seven, or two in dimension
nine, including equal projective directions modulo that subspace.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W : Submodule K V} {x y : V}

variable [Finite V]

theorem common_partner (O : Model K V) (a : x ∉ W) (b : y ∉ W) :
    ∃ v ∈ perp O.B W, O.B v x = 1 ∧ O.B v y ≠ 0 := by
  have one (z : V) (e : z ∉ W) : ∃ v ∈ perp O.B W, O.B v z = 1 := by
    obtain ⟨f,h,k⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[K] K) e 1
    obtain ⟨v,rfl⟩ := represents O.B f
    exact ⟨v,fun w m => DFunLike.congr_fun h ⟨w,m⟩,k⟩
  obtain ⟨v,h,p⟩ := one x a
  obtain ⟨w,k,q⟩ := one y b
  by_cases e : O.B v y = 0
  · by_cases l : O.B w x = 0
    · exact ⟨v+w,(perp O.B W).add_mem h k,by rw [O.B.add_left,p,l,add_zero],
        by rw [O.B.add_left,e,q,zero_add]; exact one_ne_zero⟩
    let c := O.s.σ (O.B w x)⁻¹
    have m : O.B.σ c = (O.B w x)⁻¹ := by rw [O.twist,O.s.invol]
    exact ⟨c • w,(perp O.B W).smul_mem _ k,by rw [O.B.scale_left,m,inv_mul_cancel₀ l],
      by rw [O.B.scale_left,m,q,mul_one]; exact inv_ne_zero l⟩
  exact ⟨v,h,p,e⟩

theorem move_extension [Finite K] (room : 7 ≤ finrank K V)
    (d : finrank K W ≤ 1 ∨ 9 ≤ finrank K V ∧ finrank K W ≤ 2)
    (a : Extends O W x) (b : Extends O W y) :
    ∃ g : Derived O, (∀ w ∈ W, g.val w = w) ∧ g.val x = y := by
  obtain ⟨g,m,k,e⟩ := Simplicity.match_space (.inl (by omega)) (Simplicity.room O (by omega))
    a.out b.out (fun w t => (b.orth w t).trans (a.orth w t).symm)
    (b.good.1.trans a.good.1.symm) (b.good.2.trans a.good.2.symm)
  exact ⟨⟨g,Simplicity.contained O m⟩,k,e⟩

end QIso.Supplement.Recognition
