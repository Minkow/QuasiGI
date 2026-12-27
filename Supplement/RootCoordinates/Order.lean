import Supplement.RootIntervals.Unit

/-!
# Reading the six parameters in angular order

The first entry of the angular sequence is the long root.
It is the left simple root for split groups and the right
simple root in the cubic orientation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}

structure Orientation (P : Coordinates K F G) (C : Coroots L G) (i : Bool) : Prop where
  short : P.short.s = C.turn (!i)
  long : P.long.s = C.turn i
  oneA : C.unitRoot (!i) = P.A 1
  oneB : C.unitRoot i = P.B 1
  baseA : Set.range P.A = ↑(C.pos (!i))
  baseB : Set.range P.B = ↑(C.pos i)

namespace Orientation

theorem split (C : Coroots (Edge.split F) G) :
    Orientation (Coordinates.split C) C true := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem triality {h : Module.finrank F K = 3} (C : Coroots (Edge.cubic h) G) :
    Orientation (Coordinates.triality C) C false := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Algebra F K] in
theorem range_conj {X : Type v} {f : X → G} {H : Subgroup G}
    (s : G) (a : Set.range f = ↑H) :
    Set.range (fun x => MulAut.conj s (f x)) = ↑(move s H) := by
  rw [show (fun x => MulAut.conj s (f x)) = (MulAut.conj s) ∘ f from rfl,
    Set.range_comp,a]
  rfl

variable (o : Orientation P C i)
include o

theorem second : Set.range P.C = ↑(C.root i 1) := by
  unfold Coordinates.C
  rw [o.long]
  exact range_conj _ o.baseA

theorem penultimate : Set.range P.E = ↑(C.root (!i) 1) := by
  unfold Coordinates.E
  rw [o.short,C.next,Bool.not_not]
  exact range_conj _ o.baseB

theorem third : Set.range P.Z = ↑(C.root i 2) := by
  unfold Coordinates.Z
  rw [o.long]
  exact range_conj _ o.penultimate

theorem fourth : Set.range P.D = ↑(C.root (!i) 2) := by
  unfold Coordinates.D
  rw [o.short,C.next,Bool.not_not]
  exact range_conj _ o.second

theorem b : Set.range P.B = ↑(C.root i 0) := o.baseB

variable [Finite G] (R : Relations C)
include R

theorem d : Set.range P.D = ↑(C.root i 3) := by
  rw [o.fourth,R.reverse (!i) (by decide : 2 < 6),Bool.not_not]

theorem e : Set.range P.E = ↑(C.root i 4) := by
  rw [o.penultimate,R.reverse (!i) (by decide : 1 < 6),Bool.not_not]

theorem a : Set.range P.A = ↑(C.root i 5) := by
  rw [o.baseA,←R.last (!i),Bool.not_not]

end Orientation

end QIso.Supplement.Hexagon
