import Supplement.Amalgam.Pair
import Supplement.Amalgam.Reflection

/-!
# Transporting commutators back from two simple labels
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace RankTwo
variable (D : RankTwo P K G)

open StringLaw
variable [Fintype I] {x y : Vector I} {i j : I}

def n (l : List I) := (l.map D.s).prod

theorem rotate (l : List I) (r : P.Root x) :
    move (D.n l) (D.A x) = D.A (P.word l x) := by
  induction l with
  | nil => exact move_one _
  | cons i l ih =>
    change move (D.s i * D.n l) _ = _
    rw [move_mul,ih]
    exact D.motion _ _ (P.word_root l r)

theorem back (l : List I) (r : P.Root x) (t : P.Root y) :
    move (D.n l) ⁅D.A x,D.A y⁆ = ⁅D.A (P.word l x),D.A (P.word l y)⁆ := by
  rw [StringLaw.conjugate,D.rotate l r,D.rotate l t]

theorem idle (l : List I) (r : P.Root x) (t : P.Root y)
    (h : ⁅D.A (P.word l x),D.A (P.word l y)⁆ = ⊥) : ⁅D.A x,D.A y⁆ = ⊥ := by
  have f := congrArg (move (D.n l)⁻¹) ((D.back l r t).trans h)
  rw [move_inv] at f
  exact f.trans (Subgroup.map_bot _)

theorem edge (r : P.Root x) (t : P.Root y) (h : P.B x y = -1) :
    ⁅D.A x,D.A y⁆ = D.A (x+y) := by
  obtain ⟨l,i,j,p,q⟩ := P.pair_word D.obtuse r t h.ge (by omega)
  have k : P.Edge i j := by rw [Form.Edge,←p,←q,P.word_pair,h]
  have f : ⁅D.A (simple i),D.A (simple j)⁆ = D.A (simple i+simple j) := by
    have e := D.motion i _ (P.root j)
    rw [D.pos,P.reflect_edge k,add_comm] at e
    rw [D.pos,D.pos,←e]
    exact (D.exchange k true).1.symm
  have m : move (D.n l) ⁅D.A x,D.A y⁆ = move (D.n l) (D.A (x+y)) := by
    rw [D.back l r t,D.rotate l (P.add_root r t h),map_add,p,q,f]
  have w := congrArg (move (D.n l)⁻¹) m
  rwa [move_inv,move_inv] at w

theorem perpendicular (r : P.Root x) (t : P.Root y) (h : P.B x y = 0) :
    ⁅D.A x,D.A y⁆ = ⊥ := by
  obtain ⟨l,i,j,p,q⟩ := P.pair_word D.obtuse r t (by omega) h.le
  apply D.idle l r t
  rw [p,q,D.pos,D.pos]
  exact D.remote i j (by rw [←p,←q,P.word_pair,h]) true

theorem acute (r : P.Root x) (t : P.Root y) (h : P.B x y = 1) :
    ⁅D.A x,D.A y⁆ = ⊥ := by
  have e : P.B x (-y) = -1 := by rw [map_neg,h]
  obtain ⟨l,i,j,p,q⟩ := P.pair_word D.obtuse r (P.neg t) e.ge (by omega)
  have k : P.Edge i j := by rw [Form.Edge,←p,←q,P.word_pair,e]
  rw [map_neg] at q
  apply D.idle l r t
  rw [p,neg_eq_iff_eq_neg.mp q,D.pos,D.neg]
  exact D.cross (P.edge_ne k) false

end RankTwo

end QIso.Supplement.SimplyLaced
