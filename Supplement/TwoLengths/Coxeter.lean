import Supplement.TwoLengths.Data

/-!
# Lifting the rotation to the group

The sixth power reverses the simple groups without an
assumption on the order of the lift. Its cube is evaluated
on all roots by one linear formula.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P)

theorem action_n {x : V} (h : x.root) :
    move (axes P).n (T.U x) = T.U x.rotate := by
  change move ((P.axis A).s * (P.axis B).s * ((P.axis C).s * (P.axis D).s)) _ = _
  rw [move_mul,move_mul (P.axis C).s,move_mul (P.axis A).s,T.action D _ h,
    T.action C _ (h.reflect D),T.action B _ ((h.reflect D).reflect C),
    T.action A _ (((h.reflect D).reflect C).reflect B)]
  rfl

theorem rotated {x : V} (h : x.root) : x.rotate.root :=
  (((h.reflect D).reflect C).reflect B).reflect A

theorem action_cube {x : V} (h : x.root) :
    move ((axes P).n^3) (T.U x) = T.U x.half := by
  rw [pow_succ,sq,move_mul,move_mul,T.action_n h,T.action_n (rotated h),
    T.action_n (rotated (rotated h)),V.cube]

theorem action_six {x : V} (h : x.root) :
    move ((axes P).n^6) (T.U x) = T.U (-x) := by
  have a : x.half.root := (V.cube x) ▸ rotated (rotated (rotated h))
  rw [show (6:ℕ) = 3+3 from rfl,pow_add,move_mul,T.action_cube h,T.action_cube a,V.reverse]

include T in
theorem simple_reversal (i : Node) : move ((axes P).n^6) (P.pos i) = P.neg i := by
  rw [←T.pos,←T.neg,T.action_six (V.simple i).1]

theorem lift (P : Frame F K G) (m : ℕ) :
    ∃ l, RootSystem.word P l = (axes P).n ^ m := by
  induction m with
  | zero => exact ⟨[],by rw [pow_zero,RootSystem.empty]⟩
  | succ m ih =>
    obtain ⟨l,e⟩ := ih
    refine ⟨[A,B,C,D]++l,?_⟩
    rw [RootSystem.append,e,pow_succ']
    simp only [RootSystem.cons,RootSystem.empty,mul_one,axes,MixedPair.Axes.n,mul_assoc]

include T
theorem reverses : ∃ l, RootSystem.Reverses P l 1 := by
  obtain ⟨l,e⟩ := lift P 6
  exact ⟨l,fun i => e.symm ▸ T.simple_reversal i⟩

theorem rotation : (axes P).Rotation := by
  constructor
  · change move _ (P.pos A) = P.pos B
    rw [←T.pos,←T.pos,T.action_n (V.simple A).1,V.first]
  · change move _ (P.pos D) = P.pos C
    rw [←T.pos,←T.pos,←V.last,←T.action_n (V.simple C).1,move_inv]
  · exact ⟨6,T.simple_reversal A,T.simple_reversal B,T.simple_reversal C,T.simple_reversal D⟩
  intro H a b c d e f g h
  exact P.span H (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption)

end Data

end QIso.Supplement.TwoLengths
