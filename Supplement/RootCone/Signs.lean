import Supplement.RootCone.Seed
import Supplement.RootCone.Levi

/-!
# Four oppositely paired long directions

Fix the sign of the first transverse coordinate and choose
the other two signs independently. The short reflection C
transports the sign change at B to the middle coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
namespace LongPair
open V

abbrev Index := Bool × Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_inj : Function.Injective sign := by
  intro b c e
  by_cases h : b
  · have w : c := by
      by_contra n
      simp [sign,h,n] at e
    exact h.trans w.symm
  have w : ¬c := by
    intro k
    simp [sign,h,k] at e
  exact (Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr w).symm

def final (b : Bool) : List Node := if b then [B] else []
def middle (b : Bool) : List Node := if b then [C,B,C] else []
def word (i : Index) := middle i.1 ++ final i.2

theorem allowed (i : Index) : Levi (word i) := by
  unfold Levi word middle final
  simp only [List.mem_append]
  split_ifs <;> simp

theorem final_action (b : Bool) (x : V) :
    (act (final b) x).u = x.u ∧ (act (final b) x).v = x.v ∧
      (act (final b) x).w = sign b * x.w := by
  cases b <;> simp [final,step,s,u,v,w,sign]
  ring

theorem middle_action (b : Bool) (x : V) :
    (act (middle b) x).u = x.u ∧ (act (middle b) x).v = sign b * x.v ∧
      (act (middle b) x).w = x.w := by
  cases b <;> simp [middle,step,s,u,v,w,sign]
  constructor <;> ring

theorem action (i : Index) (x : V) :
    (act (word i) x).u = x.u ∧ (act (word i) x).v = sign i.1 * x.v ∧
      (act (word i) x).w = sign i.2 * x.w := by
  obtain ⟨a,b,c⟩ := final_action i.2 x
  obtain ⟨f,g,h⟩ := middle_action i.1 (act (final i.2) x)
  rw [word,compose,f,g,h,a,b,c]
  exact ⟨rfl,rfl,rfl⟩

def left (i : Index) := act (word i) (e A)
def right (i : Index) := act (word i) mate

theorem x (i : Index) : (left i).Layer := first_layer.levi (allowed i)
theorem y (i : Index) : (right i).Layer := mate_layer.levi (allowed i)

theorem away (i j : Index) : ¬Opposite (left i) (left j) := by
  intro e
  have h := e.1
  rw [left,left,(action _ _).1,(action _ _).1] at h
  exact (by decide : (-1:ℤ) ≠ -(-1)) h

theorem apart (i j : Index) : ¬Opposite (right i) (right j) := by
  intro e
  have h := e.1
  rw [right,right,(action _ _).1,(action _ _).1] at h
  exact (by decide : (1:ℤ) ≠ -1) h

theorem match_index {i j : Index} (h : Opposite (left i) (right j)) : i = j := by
  obtain ⟨_,a,b⟩ := h
  rw [left,right,(action _ _).2.1,(action _ _).2.1,show (e A).v = -1 from rfl,
    show mate.v = 1 from rfl,mul_neg_one,mul_one,neg_inj] at a
  rw [left,right,(action _ _).2.2,(action _ _).2.2,show (e A).w = -1 from rfl,
    show mate.w = 1 from rfl,mul_neg_one,mul_one,neg_inj] at b
  exact Prod.ext (sign_inj a) (sign_inj b)

end LongPair

end QIso.Supplement.TwoLengths
