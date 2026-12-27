import Supplement.RootCone.Center

/-!
# Words in the three reflections fixing the highest root

These words preserve the first grade. Their lifts fix the
center line pointwise, so they transport commutator equations
with the same central coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node

def Levi (l : List Node) : Prop := A ∉ l

namespace V

def act (l : List Node) (x : V) := l.foldr s x

@[simp] theorem nil (x : V) : act [] x = x := rfl

theorem step (i : Node) (l : List Node) (x : V) : act (i::l) x = s i (act l x) := rfl

theorem compose (l t : List Node) (x : V) : act (l++t) x = act l (act t x) :=
  List.foldr_append

theorem act_root {x : V} (m : x.root) (l : List Node) : (act l x).root := by
  induction l with
  | nil => exact m
  | cons i l h => exact h.reflect i

theorem Layer.simple_step {x : V} (m : x.Layer) {i : Node} (n : i ≠ A) :
    (s i x).Layer := by
  have k : (e i).a = 0 := by cases i <;> first | rfl | exact (n rfl).elim
  have h : x ≠ e i := fun t => one_ne_zero (m.first.symm.trans ((congrArg V.a t).trans k))
  refine ⟨m.pos.reflect h,?_⟩
  cases i
  · exact (n rfl).elim
  all_goals exact m.first

theorem Layer.levi {x : V} (m : x.Layer) {l : List Node} (e : Levi l) : (act l x).Layer := by
  induction l with
  | nil => exact m
  | cons i l h =>
    have a : A ≠ i ∧ Levi l := by simpa only [Levi,List.mem_cons,not_or] using e
    exact (h a.2).simple_step (Ne.symm a.1)

theorem invariant {i : Node} (n : i ≠ A) : s i highest = highest := by
  cases i
  · exact (n rfl).elim
  all_goals rfl

end V

variable {F K G : Type v} [Field F] [Field K] [Group G]

namespace Data
variable {P : Frame F K G} (T : Data P)

theorem transport (l : List Node) {x : V} (m : x.root) :
    move (RootSystem.word P l) (T.U x) = T.U (V.act l x) := by
  induction l with
  | nil => exact move_one _
  | cons i l ih =>
    rw [RootSystem.cons,move_mul,ih,T.action _ _ (V.act_root m l),V.step]

theorem silent {l : List Node} (e : Levi l) {z : G} (m : z ∈ T.center) :
    MulAut.conj (RootSystem.word P l) z = z := by
  induction l with
  | nil => rw [RootSystem.empty,map_one]; rfl
  | cons i l ih =>
    have a : A ≠ i ∧ Levi l := by simpa only [Levi,List.mem_cons,not_or] using e
    rw [RootSystem.cons,map_mul,MulAut.mul_apply,ih a.2]
    exact (T.simple_center (V.invariant (Ne.symm a.1)) m).mul_inv_cancel

end Data

end QIso.Supplement.TwoLengths
