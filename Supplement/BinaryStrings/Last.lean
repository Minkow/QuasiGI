import Supplement.BinaryStrings.Array
import Supplement.CentralCoordinates.Swap

/-!
# The long-root motions at a single index

A long-root element gives the forward twist. Its rank-one
turn reverses that pair and fixes the other two pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node ShortPair

theorem unused_low {i : Slot} (h : i ≠ .last) :
    (ShortPair.left i).w = 0 ∧ V.s B (ShortPair.left i) = ShortPair.left i := by
  cases i
  · exact (h rfl).elim
  all_goals exact ⟨rfl,rfl⟩

theorem unused_high {i : Slot} (h : i ≠ .last) :
    (ShortPair.right i).w = 0 ∧ V.s B (ShortPair.right i) = ShortPair.right i := by
  cases i
  · exact (h rfl).elim
  all_goals exact ⟨rfl,rfl⟩

open CentralCoordinates
open Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem last_twist (t : F) : ∃ g, (r.coords s).Twist .last t g := by
  obtain ⟨g,m,h⟩ := r.shear s t
  have e : g ∈ T.U (V.e B) := (T.pos B).ge m
  refine ⟨g,fun u => (StringLaw.quiet (T.central (V.simple B)) (r.mem u) e).symm.mul_inv_cancel,
    ?_,?_,?_⟩
  · intro i x
    by_cases n : i = .last
    · subst i
      exact (StringLaw.quiet (T.short_end s.weights 2) e (r.y_mem s .last x)).mul_inv_cancel
    exact (StringLaw.quiet (T.unused s (ShortPair.y i) (unused_high n).1)
      e (r.y_mem s i x)).mul_inv_cancel
  · intro x
    rw [r.last_x,r.last_y]
    exact h x
  intro i n x
  exact (StringLaw.quiet (T.unused s (ShortPair.x i) (unused_low n).1)
    e (r.x_mem s i x)).mul_inv_cancel

theorem last_swap : ∃ g, (r.coords s).Exchanges .last g := by
  obtain ⟨a,h⟩ := r.initial
  refine ⟨Pin.turn (P.axis B) a,
    fun x => (T.turn_center (i := B) rfl a (r.mem x)).mul_inv_cancel,?_,?_,?_,?_⟩
  · intro x
    rw [r.last_y,r.last_x,←r.interchange s h]
    exact turn_pair (axes P).B a _
  · intro x
    rw [r.last_x,r.last_y]
    exact r.interchange s h x
  · intro i n x
    exact T.stationary (ShortPair.y i).pos (unused_high n).2
      (T.unused s (ShortPair.y i) (unused_high n).1) a (r.y_mem s i x)
  intro i n x
  exact T.stationary (ShortPair.x i).pos (unused_low n).2
    (T.unused s (ShortPair.x i) (unused_low n).1) a (r.x_mem s i x)

end Data.Family

end QIso.Supplement.TwoLengths
