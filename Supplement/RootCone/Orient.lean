import Supplement.RootCone.Dual
import Supplement.TwoLengths.Data

/-!
# A word making all strictly selected roots positive

Zero values of the form can be ignored. The word is
constructed by strict descent on the number of negative
values on the original positive roots.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

namespace V

def Signed (x : V) : Prop := x.pos ∨ (-x).pos

theorem negneg (x : V) : -(-x) = x := by
  change V.mk (- -x.a) (- -x.b) (- -x.c) (- -x.d) = x
  simp only [neg_neg]

theorem Signed.valid {x : V} (p : x.Signed) : x.root := by
  rcases p with h|h
  · exact h.1
  simpa only [negneg] using h.1.neg

theorem Signed.negative {x : V} (p : x.Signed) : (-x).Signed :=
  Or.symm (by rw [negneg]; exact p)

theorem pos.signed {x : V} (p : x.pos) (i : Node) : (s i x).Signed := by
  by_cases h : x = e i
  · rw [h,pivot]
    exact (Signed.negative (Or.inl (simple i)))
  exact Or.inl (p.reflect h)

theorem Signed.act {x : V} (p : x.Signed) (i : Node) : (s i x).Signed := by
  rcases p with h|h
  · exact h.signed i
  have a := (h.signed i).negative
  rwa [reflect_neg,negneg] at a

theorem Signed.positive_of_eval {f x : V} (p : x.Signed)
    (h : ∀ i, 0 ≤ f.eval (e i)) (m : 0 < f.eval x) : x.pos := by
  apply p.resolve_right
  intro z
  have k := f.evaluate _ h z.2
  rw [eval_neg] at k
  omega

end V

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

theorem orient (h : Multipliers P) (f : V) :
    ∃ l : List Node, ∀ x : V, x.Signed → 0 < f.eval x →
      move (RootSystem.word P l) (T.U x) ≤ (T.chart h).U := by
  by_cases b : ∀ i, 0 ≤ f.eval (V.e i)
  · refine ⟨[],fun x p m => ?_⟩
    rw [RootSystem.empty,move_one]
    exact (T.chart h).root ⟨x,p.positive_of_eval b m⟩
  push Not at b
  obtain ⟨i,t⟩ := b
  have k := V.progress t
  obtain ⟨l,w⟩ := orient h (V.adjoint i f)
  refine ⟨l++[i],fun x p m => ?_⟩
  rw [RootSystem.append,RootSystem.cons,RootSystem.empty,mul_one,move_mul,T.action _ _ p.valid]
  exact w _ (p.act i) (by rwa [V.adjoint_action,V.twice])
termination_by f.bad

end Data

end QIso.Supplement.TwoLengths
