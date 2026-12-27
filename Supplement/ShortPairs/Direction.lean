import Supplement.ShortPairs.Plane
import Supplement.RootCone.Levi

/-!
# A rank-one group at the lower short root

Transport the simple short group across the double edge
and then to grade one. Its reflection interchanges the two
long ends and preserves the other short root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]

def path : List Node := [A,C,D,B]

def direction (P : Frame F K G) : Axis K G where
  j := (MulAut.conj (RootSystem.word P path)).toMonoidHom.comp (P.axis C).j
  faithful := (MulAut.conj _).injective.comp (P.axis C).faithful

namespace Data
variable {P : Frame F K G} (T : Data P)

theorem direction_pos : (direction P).pos = T.U V.shortMinus := by
  have d : (direction P).pos = move (RootSystem.word P path) (P.axis C).pos := by
    ext g
    constructor
    · rintro ⟨a,rfl⟩
      exact move_intro _ ((P.axis C).X_mem a)
    rintro ⟨z,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  rw [d,show (P.axis C).pos = T.U (V.e C) from (T.pos C).symm,T.transport _ (V.simple C).1]
  rfl

theorem direction_step {x : V} (m : x.root) :
    move (direction P).s (T.U (V.act path x)) = T.U (V.act path (V.s C x)) := by
  have b : (direction P).s = MulAut.conj (RootSystem.word P path) (P.axis C).s := by
    rw [Axis.s,Axis.reflection,Axis.s,Axis.reflection,map_mul,map_mul]
    rfl
  rw [b,MulAut.conj_apply,move_mul,move_mul,←T.transport _ m,move_inv,
    T.action C _ m,T.transport _ (m.reflect C)]

theorem direction_up : move (direction P).s (T.U (V.e B)) = T.center := by
  exact T.direction_step (x := V.act path.reverse (V.e B))
    (V.act_root (V.simple B).1 _)

theorem direction_down : move (direction P).s T.center = T.U (V.e B) := by
  exact T.direction_step (x := V.act path.reverse V.highest)
    (V.act_root V.highest_pos.1 _)

theorem direction_side : move (direction P).s (T.U V.shortPlus) = T.U V.shortPlus := by
  exact T.direction_step (x := V.act path.reverse V.shortPlus)
    (V.act_root V.plus_layer.pos.1 _)

end Data

end QIso.Supplement.TwoLengths
