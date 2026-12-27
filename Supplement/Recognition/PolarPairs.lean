import Supplement.Recognition.PolarLeast
import Supplement.Recognition.LinearLeast
import Supplement.Faces.Neighbor

/-!
# Orbits of ordered pairs of singular points

Fix one point. Two opposite partners are conjugate by a translation.
Two perpendicular partners are conjugate by transport in the residue,
with at least three coordinates left.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {X Y Z W : PolarPoint O}

def Orth (X Y : PolarPoint O) : Prop := O.B X.vec Y.vec = 0

theorem orth_self (X : PolarPoint O) : Orth X X := X.good.1

theorem Orth.flip (h : Orth X Y) : Orth Y X := O.B.flip_zero h

theorem orth_rep {x y : V} (a : x ≠ 0) (b : y ≠ 0) (m : x ∈ X.line) (n : y ∈ Y.line) :
    Orth X Y ↔ O.B x y = 0 := by
  obtain ⟨c,c0,e⟩ := X.transfer X a X.nz m X.mem rfl
  obtain ⟨d,d0,f⟩ := Y.transfer Y b Y.nz n Y.mem rfl
  rw [Orth,e,f,O.B.scale_left,O.B.scale,mul_eq_zero,mul_eq_zero]
  have u : O.B.σ c ≠ 0 := fun h => c0 (O.B.σ.injective (h.trans (map_zero _).symm))
  simp only [u,d0,false_or]

theorem nonorth_ne (h : ¬ Orth X Y) : X ≠ Y := fun e => h (e ▸ orth_self X)

theorem polar_invariant {G : Type u} [Group G] (C : Cover (Derived O) G) (g : G)
    (X Y : PolarPoint O) :
    Orth (polarAction C g X) (polarAction C g Y) ↔ Orth X Y := by
  obtain ⟨g,rfl⟩ := C.onto g
  rw [orth_rep (g.val.map_ne_zero_iff.mpr X.nz) (g.val.map_ne_zero_iff.mpr Y.nz)
    (C.act_mem _ g X.mem) (C.act_mem _ g Y.mem),(inside O g.property).1]
  rfl

theorem scale_out {x y : V} (h : y ∉ (K ∙ x : Submodule K V)) (c : K) :
    y ∉ (K ∙ (c • x) : Submodule K V) := by
  intro m
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp m
  exact h (mem_span_singleton.mpr ⟨d*c,mul_smul d c x⟩)

theorem opposite (X : PolarPoint O) : ∃ Y, ¬ Orth X Y := by
  obtain ⟨v,k⟩ := O.unit X.nz
  obtain ⟨c,e,t,q⟩ := O.adjust X.good.1 X.good.2 k
  have n : v + c • X.vec ≠ 0 := fun u => one_ne_zero (e.symm.trans (by rw [u]; simp))
  let Y : PolarPoint O := Point.ofVec K n ⟨t,q⟩
  refine ⟨Y,fun h => one_ne_zero (e.symm.trans ?_)⟩
  exact (orth_rep n X.nz (Point.ofVec_mem K n (show Singular O _ from ⟨t,q⟩)) X.mem).mp h.flip

section Pairs
variable [Finite K] [Finite V] (hi : PolarRange O) {G : Type u} [Group G]
  (C : Cover (Derived O) G)
include hi

theorem partners {x y z : V} (s : Singular O x)
    (m : y ∉ (K ∙ x : Submodule K V)) (k : z ∉ (K ∙ x : Submodule K V))
    (t : Singular O y) (r : Singular O z) (e : O.B x y = 0 ↔ O.B x z = 0) :
    Faces.Swing O (K ∙ x) y z := by
  by_cases b : O.B x y = 0
  · have a {v : V} (p : O.B x v = 0) : v ∈ perp O.B (K ∙ x) := by
      intro w h
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
      rw [O.B.scale,O.B.flip_zero p,mul_zero]
    have := hi.dim
    exact Faces.swing hi ⟨m,t,a b⟩ ⟨k,r,a (e.mp b)⟩ (by have := size_line K x; omega)
  have u : O.B x z ≠ 0 := fun h => b (e.mpr h)
  let i := (O.B x y)⁻¹
  let j := (O.B x z)⁻¹
  have p : O.B x (i • y) = 1 := by rw [O.B.scale,inv_mul_cancel₀ b]
  have q : O.B x (j • z) = 1 := by rw [O.B.scale,inv_mul_cancel₀ u]
  obtain ⟨g,l,fix,h⟩ := Simplicity.at_pivot hi s p q
    ((r.scale j).1.trans (t.scale i).1.symm) ((r.scale j).2.trans (t.scale i).2.symm)
  have fx : g x = x := by
    apply fix _ s.1
    have r := O.B.swap x (j • z)
    have l := O.B.swap x (i • y)
    rw [q] at r
    rw [p] at l
    exact r.trans l.symm
  have ni : i ≠ 0 := inv_ne_zero b
  refine ⟨⟨g,Simplicity.contained O l⟩,?_,i⁻¹*j,mul_ne_zero (inv_ne_zero ni) (inv_ne_zero u),?_⟩
  · intro w a
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp a
    rw [map_smul,fx]
  rw [map_smul] at h
  exact (inv_smul_smul₀ ni (g y)).symm.trans
    ((congrArg (i⁻¹ • ·) h).trans (smul_smul _ _ _))

theorem polar_pairs (a : X ≠ Y) (b : Z ≠ W) (e : Orth X Y ↔ Orth Z W) :
    ∃ g, polarAction C g X = Z ∧ polarAction C g Y = W := by
  have aux (T : PolarPoint O) : Extends O ⊥ T.vec :=
    ⟨by rw [mem_bot]; exact T.nz,T.good,fun w h => by rw [mem_bot] at h; rw [h,O.B.zero_right]⟩
  have := hi.dim
  obtain ⟨g,_,c,d,t⟩ := Faces.swing hi (aux X) (aux Z) (by rw [finrank_bot]; omega)
  have l := Point.distinct a.symm
  have m := Point.distinct b.symm
  rw [X.span_eq] at l
  rw [Z.span_eq] at m
  have k : g.val Y.vec ∉ (K ∙ Z.vec : Submodule K V) := by
    intro u
    obtain ⟨j,p⟩ := mem_span_singleton.mp u
    refine l (mem_span_singleton.mpr ⟨j/c,g.val.injective ?_⟩)
    rw [map_smul,t,smul_smul,div_mul_cancel₀ _ d,p]
  have h : O.B Z.vec (g.val Y.vec) = 0 ↔ O.B Z.vec W.vec = 0 := by
    have v := (inside O g.property).1 X.vec Y.vec
    rw [t,O.B.scale_left] at v
    change _ ↔ Orth Z W
    rw [←e,Orth,←v,mul_eq_zero]
    simp only [(map_ne_zero O.B.σ).mpr d,false_or]
  obtain ⟨f,r,j,_,w⟩ := partners hi Z.good k m (Y.good.image (inside O g.property)) W.good h
  refine ⟨_,C.hit _ (f*g) X.nz X.mem ?_,C.hit _ (f*g) Y.nz Y.mem ?_⟩
  · change f.val (g.val X.vec) ∈ Z.line
    rw [t,map_smul,r Z.vec (mem_span_singleton_self _)]
    exact Z.line.smul_mem c Z.mem
  change f.val (g.val Y.vec) ∈ W.line
  rw [w]
  exact W.line.smul_mem j W.mem

end Pairs

variable [Finite K] [Finite V] (cap : 9 ≤ finrank K V) {G : Type u} [Group G]
  (C : Cover (Derived O) G)
include cap

theorem adjacent (X : PolarPoint O) : ∃ Y, X ≠ Y ∧ Orth X Y := by
  obtain ⟨y,h⟩ := extend_singular cap O X.line (by rw [X.span_eq]; exact (size_line K _).trans (by decide))
  let Y : PolarPoint O := Point.ofVec K h.nz h.good
  have m : y ∈ Y.line := Point.ofVec_mem K h.nz h.good
  exact ⟨Y,fun e => h.out (e.symm ▸ m),
    (orth_rep X.nz h.nz X.mem m).mpr (O.B.flip_zero (h.orth _ X.mem))⟩

theorem polar_not_doubly : ¬ Doubly (polarAction C) := by
  obtain ⟨X⟩ := has_points cap O
  obtain ⟨Y,a,e⟩ := adjacent cap X
  obtain ⟨Z,b⟩ := opposite X
  intro t
  obtain ⟨g,m,n⟩ := t X Y X Z a (nonorth_ne b)
  have k := (polar_invariant C g X Y).mpr e
  rw [m,n] at k
  exact b k

end QIso.Supplement.Recognition
