import Supplement.Faces.Swing
import Supplement.RankTwo.Coefficients

/-!
# One orbit of extensions

Adjust a vector outside the plane of two nonperpendicular points.
If the new singular direction is perpendicular to the second
point, subtract a multiple of that point to make it perpendicular
to both. In a split four-space a third singular direction
in the same hyperbolic plane supplies the pivot.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Faces
open Module Submodule Polar Isometry Recognition
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W L : Submodule K V} {x y z r : V}

variable [Finite K] [Finite V]

theorem outside_pair (a : Extends O W x) (b : Extends O W y)
    (k : O.B y x ≠ 0) (room : 2 * finrank K W + 3 ≤ finrank K V) :
    ∃ z ∉ W ⊔ plane K x y, Singular O z ∧ z ∈ perp O.B W ∧ O.B z x = 1 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let L := W ⊔ plane K x y
  let D := perp O.B W
  have d : ¬ D ≤ L := by
    intro l
    have i := (Submodule.finrank_mono l).trans (finrank_add_le_finrank_add_finrank W (plane K x y))
    have e : finrank K W + finrank K D = finrank K V := codimension O.B W
    have f := plane_size K x y
    omega
  obtain ⟨v,h,n⟩ := Set.not_subset.mp d
  have mx : x ∈ L := Submodule.mem_sup_right (Submodule.mem_sup_left (mem_span_singleton_self _))
  have my : y ∈ L := Submodule.mem_sup_right (Submodule.mem_sup_right (mem_span_singleton_self _))
  have t : ∃ r ∈ D, r ∉ L ∧ O.B r x ≠ 0 := by
    by_cases c : O.B v x = 0
    · refine ⟨v+y,D.add_mem h b.orth,fun e => n ?_,by rw [O.B.add_left,c,zero_add]; exact k⟩
      simpa only [add_sub_cancel_right] using L.sub_mem e my
    exact ⟨v,h,n,c⟩
  obtain ⟨r,i,o,p⟩ := t
  let c := O.s.σ (O.B r x)⁻¹
  have u : O.B (c • r) x = 1 := by
    rw [O.B.scale_left,O.twist,show O.s.σ c = (O.B r x)⁻¹ from O.s.invol _,inv_mul_cancel₀ p]
  obtain ⟨j,l,f,g⟩ := O.adjust a.good.1 a.good.2 u
  refine ⟨_,fun m => o ?_,⟨f,g⟩,D.add_mem (D.smul_mem c i) (D.smul_mem j a.orth),l⟩
  have nc : c ≠ 0 := (map_ne_zero O.s.σ).mpr (inv_ne_zero p)
  simpa only [add_sub_cancel_right,inv_smul_smul₀ nc] using
    L.smul_mem c⁻¹ (L.sub_mem m (L.smul_mem j mx))

theorem split_swing (hi : PolarRange O) (s : LowPolar.SplitCase O)
    (a : Extends O W x) (b : Extends O W y) (n : O.B y x ≠ 0) :
    Swing O W x y := by
  let c := (O.B y x)⁻¹
  have t := a.good.scale c
  have r : O.B y (c • x) = 1 := by rw [O.B.scale,inv_mul_cancel₀ n]
  let P : Pair O := ⟨_,_,t.1,b.good.1,r,t.2,b.good.2⟩
  obtain ⟨d,u,f⟩ := RankOne.partner_parameter P s
  have z := (admissible_iff t b.good r d).mpr f
  refine pivot hi a b z ((perp O.B W).add_mem b.orth
    ((perp O.B W).smul_mem _ ((perp O.B W).smul_mem _ a.orth))) ?_ ?_
  · rw [O.B.add_left,O.B.scale_left,O.B.scale_left,a.good.1,mul_zero,mul_zero,add_zero]
    exact n
  intro h
  have h' := O.B.flip_zero h
  rw [O.B.add,b.good.1,O.B.scale,r,mul_one,zero_add] at h'
  exact u h'

theorem swing (hi : PolarRange O) (a : Extends O W x) (b : Extends O W y)
    (room : 2 * finrank K W + 3 ≤ finrank K V ∨ finrank K V = 4) : Swing O W x y := by
  by_cases k : O.B y x = 0
  · exact across hi a b (O.B.flip_zero k)
  by_cases four : finrank K V = 4
  · exact split_swing hi (hi.resolve_left (by omega)).2.1 a b k
  have room := room.resolve_right four
  obtain ⟨z,o,s,p,h⟩ := outside_pair a b k room
  by_cases t : O.B z y = 0
  · let c := O.s.σ (O.B y x)⁻¹
    have m : O.B (c • y) x = 1 := by
      rw [O.B.scale_left,O.twist,show O.s.σ c = (O.B y x)⁻¹ from O.s.invol _,inv_mul_cancel₀ k]
    have d : Extends O W (z - c • y) := by
      refine ⟨?_,?_,(perp O.B W).sub_mem p ((perp O.B W).smul_mem _ b.orth)⟩
      · intro l
        exact o (Submodule.mem_sup.mpr ⟨_,l,_,(plane K x y).smul_mem c
          (Submodule.mem_sup_right (mem_span_singleton_self _)),sub_add_cancel _ _⟩)
      rw [sub_eq_add_neg,←neg_smul]
      exact s.add (b.good.scale _) (by rw [O.B.scale,t,mul_zero])
    exact (across hi a d (O.B.flip_zero (by rw [O.B.sub_left,h,m,sub_self]))).trans
      (across hi d b (by rw [O.B.sub_left,O.B.scale_left,b.good.1,mul_zero,t,sub_zero]))
  exact pivot hi a b s p (h.trans_ne one_ne_zero) t

end QIso.Supplement.Faces
