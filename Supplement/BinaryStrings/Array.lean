import Supplement.BinaryStrings.Twist
import Supplement.BinaryStrings.Fixed
import Supplement.BinaryStrings.Single
import Supplement.ShortPairs.Blocks
import Supplement.CentralCoordinates.Changes

/-!
# The central coordinates in characteristic two

For each sign the three parameters are transported from
the last position. Their ranges are the corresponding
root groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

def coords (s : Split P) : CentralCoordinates.Array Slot F G where
  z := r.line
  x i := MonoidHom.mk' (fun x => low P i x.toAdd) (by
    intro x y
    change low P i (x.toAdd + y.toAdd) = _
    rw [low,Hexagon.Axis.plus,map_mul]
    rfl)
  y i := MonoidHom.mk' (fun x => r.high (fun t => t^2) i x.toAdd) (by
    intro x y
    change MulAut.conj (RootSystem.word P (word i)) (r.companion (x.toAdd + y.toAdd)) = _
    rw [r.companion_add s,map_mul]
    rfl)

theorem x_mem (i : Slot) (x : F) :
    root ((r.coords s).x i) x ∈ T.U (ShortPair.left i) := low_mem T i x

theorem y_mem (i : Slot) (x : F) :
    root ((r.coords s).y i) x ∈ T.U (ShortPair.right i) :=
  r.high_mem (Coefficient.split s) 2 i x

theorem x_full (i : Slot) {g : G} (m : g ∈ T.U (ShortPair.left i)) :
    ∃ x, root ((r.coords s).x i) x = g := by
  rw [ShortPair.left,←T.transport _ V.minus_layer.pos.1,←T.direction_pos] at m
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := m
  exact ⟨x,rfl⟩

theorem y_full (i : Slot) {g : G} (m : g ∈ T.U (ShortPair.right i)) :
    ∃ x, root ((r.coords s).y i) x = g := by
  rw [ShortPair.right,←T.transport _ V.plus_layer.pos.1] at m
  obtain ⟨u,h,rfl⟩ := m
  obtain ⟨x,rfl⟩ := r.covers s h
  exact ⟨x,rfl⟩

theorem last_x (x : F) : root ((r.coords s).x .last) x = (direction P).X x := by
  change MulAut.conj (RootSystem.word P []) ((direction P).X x) = _
  rw [RootSystem.empty,map_one]
  rfl

theorem last_y (x : F) : root ((r.coords s).y .last) x = r.companion x := by
  change MulAut.conj (RootSystem.word P []) (r.companion x) = _
  rw [RootSystem.empty,map_one]
  rfl

end Data.Family

end QIso.Supplement.TwoLengths
