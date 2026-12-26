import Supplement.Recognition.Constraint

/-!
# Recognizing projective sections from perpendicularity

A singular point is on the join of two points exactly when every
common perpendicular point is perpendicular to it, in the indicated range.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {X Y Z T : PolarPoint O}

def Between (X Y Z : PolarPoint O) := Z.vec ∈ plane K X.vec Y.vec

theorem between_mem {z : V} (n : z ≠ 0) (m : z ∈ Z.line) :
    Between X Y Z ↔ z ∈ plane K X.vec Y.vec := by
  rw [Between,←span_singleton_le_iff_mem,←Z.span_eq,Z.span_of_mem n m,span_singleton_le_iff_mem]

theorem join_closed (z : Between X Y Z) (a : Orth T X) (b : Orth T Y) : Orth T Z :=
  perp_plane a b _ z

theorem plane_L (K : Type v) [Field K] [Module K V] (x y : V) :
    x ∈ plane K x y := Submodule.mem_sup_left (mem_span_singleton_self _)

theorem plane_R (K : Type v) [Field K] [Module K V] (x y : V) :
    y ∈ plane K x y := Submodule.mem_sup_right (mem_span_singleton_self _)

theorem third (h : X ≠ Y) (u : Orth X Y) :
    ∃ Z, Z ≠ X ∧ Z ≠ Y ∧ Between X Y Z := by
  have nx : X.vec + Y.vec ∉ X.line := by
    intro m
    apply Point.distinct h.symm
    simpa only [add_sub_cancel_left] using X.line.sub_mem m X.mem
  have ny : X.vec + Y.vec ∉ Y.line := by
    intro m
    apply Point.distinct h
    simpa only [add_sub_cancel_right] using Y.line.sub_mem m Y.mem
  have n : X.vec + Y.vec ≠ 0 := fun t => nx (t.symm ▸ X.line.zero_mem)
  let Z : PolarPoint O := Point.ofVec K n (X.good.add Y.good u)
  have m : X.vec + Y.vec ∈ Z.line := Point.ofVec_mem K n _
  refine ⟨Z,fun e => nx (e ▸ m),fun e => ny (e ▸ m),(between_mem n m).mpr ?_⟩
  exact (plane K _ _).add_mem (plane_L K _ _) (plane_R K _ _)

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
include hi

theorem realize_point (O : Model K V) {U : Submodule K V} (d : finrank K U ≤ 3)
    (f : Dual K V) {x : V} (m : x ∈ U) (h : Singular O x) (a : f x ≠ 0) :
    ∃ T : PolarPoint O, T.vec ∉ U ∧
      ∀ X : PolarPoint O, X.vec ∈ U → (Orth T X ↔ f X.vec = 0) := by
  obtain ⟨v,n,s,t⟩ := realize_singular hi O d f m h a
  have nz : v ≠ 0 := fun h => n (h.symm ▸ U.zero_mem)
  let T : PolarPoint O := Point.ofVec K nz s
  have m : v ∈ T.line := Point.ofVec_mem K nz s
  refine ⟨T,?_,fun X h => ?_⟩
  · intro k
    exact n (((span_singleton_le_iff_mem _ _).mpr k) (T.span_eq ▸ m))
  rw [orth_rep nz X.nz m X.mem,t _ h]

theorem between_iff : Between X Y Z ↔ ∀ T, Orth T X → Orth T Y → Orth T Z := by
  refine ⟨fun h _ => join_closed h,fun u => ?_⟩
  by_contra n
  obtain ⟨f,k,a⟩ := functional (show Z.vec ∉ plane K X.vec Y.vec from n)
  let L := plane K X.vec Y.vec
  obtain ⟨S,_,b⟩ := realize_point hi O (U := L ⊔ K ∙ Z.vec)
    ((grow L Z.vec).trans (by have : finrank K L ≤ 2 := plane_size K _ _; omega)) f
    (Submodule.mem_sup_right (mem_span_singleton_self Z.vec)) Z.good (a.trans_ne one_ne_zero)
  have sx := (b X (Submodule.mem_sup_left (plane_L K _ _))).mpr (k _ (plane_L K _ _))
  have sy := (b Y (Submodule.mem_sup_left (plane_R K _ _))).mpr (k _ (plane_R K _ _))
  exact one_ne_zero (a.symm.trans ((b Z (Submodule.mem_sup_right
    (mem_span_singleton_self _))).mp (u S sx sy)))

end QIso.Supplement.Recognition
