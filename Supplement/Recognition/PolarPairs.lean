import Supplement.Recognition.PolarLeast
import Supplement.Recognition.LinearLeast
import Supplement.Simplicity.Transport

/-!
# Orbits of ordered pairs of singular points

Both kinds of distinct pairs exist. The pairing can be normalized
by rescaling a representative in the linear variable.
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

theorem normalize_pair (e : Orth X Y ↔ Orth Z W) :
    ∃ c : K, c ≠ 0 ∧ O.B W.vec (c • Z.vec) = O.B Y.vec X.vec := by
  by_cases t : Orth X Y
  · exact ⟨1,one_ne_zero,by rw [one_smul]; exact (e.mp t).flip.trans t.flip.symm⟩
  have h : O.B Y.vec X.vec ≠ 0 := fun k => t (Orth.flip k)
  have k : O.B W.vec Z.vec ≠ 0 := fun a => t (e.mpr (Orth.flip a))
  exact ⟨_,div_ne_zero h k,by rw [O.B.scale,div_mul_cancel₀ _ k]⟩

theorem opposite (X : PolarPoint O) : ∃ Y, ¬ Orth X Y := by
  obtain ⟨v,k⟩ := O.unit X.nz
  obtain ⟨c,e,t,q⟩ := O.adjust X.good.1 X.good.2 k
  have n : v + c • X.vec ≠ 0 := fun u => one_ne_zero (e.symm.trans (by rw [u]; simp))
  let Y : PolarPoint O := Point.ofVec K n ⟨t,q⟩
  refine ⟨Y,fun h => one_ne_zero (e.symm.trans ?_)⟩
  exact (orth_rep n X.nz (Point.ofVec_mem K n (show Singular O _ from ⟨t,q⟩)) X.mem).mp h.flip

section Pairs
variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V) {G : Type u} [Group G]
  (C : Cover (Derived O) G)
include hi

theorem polar_pairs (a : X ≠ Y) (b : Z ≠ W) (e : Orth X Y ↔ Orth Z W) :
    ∃ g, polarAction C g X = Z ∧ polarAction C g Y = W := by
  obtain ⟨c,n,t⟩ := normalize_pair e
  have h := smul_ne_zero n Z.nz
  have l := Point.distinct a.symm
  have m := Point.distinct b.symm
  rw [X.span_eq] at l
  rw [Z.span_eq] at m
  obtain ⟨g,tg,_,gx⟩ := Simplicity.match_one (O := O) hi (w := 0)
    (y := X.vec) (z := c • Z.vec)
    (by rw [span_zero_singleton,Submodule.mem_bot]; exact X.nz)
    (by rwa [span_zero_singleton,Submodule.mem_bot])
    (by rw [O.B.zero_right,O.B.zero_right])
    ((Z.good.scale c).1.trans X.good.1.symm) ((Z.good.scale c).2.trans X.good.2.symm)
  have ig := inside O (Simplicity.contained O tg)
  have k : g Y.vec ∉ (K ∙ (c • Z.vec) : Submodule K V) := by
    rw [←gx]
    intro u
    obtain ⟨j,p⟩ := mem_span_singleton.mp u
    exact l (mem_span_singleton.mpr ⟨j,g.injective ((map_smul g j _).trans p)⟩)
  obtain ⟨f,tf,fx,fy⟩ := Simplicity.match_one hi k (scale_out m c)
    (t.trans (by rw [←gx,ig.1])) (by rw [ig.1,W.good.1,Y.good.1]) (by rw [ig.2,W.good.2,Y.good.2])
  let d : Derived O := ⟨f*g,Simplicity.contained O ((Simplicity.elementary O).mul_mem tf tg)⟩
  refine ⟨_,C.hit _ d X.nz X.mem ?_,C.hit _ d Y.nz Y.mem ?_⟩
  · change f (g X.vec) ∈ Z.line
    rw [gx,fx]
    exact Z.line.smul_mem c Z.mem
  exact fy.symm ▸ W.mem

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
