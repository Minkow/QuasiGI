import Supplement.Panels.Frame
import Supplement.Lattice.Longest

/-!
# Local data for a simply laced group

Only upper inclusions are required of commutators. The lower
inclusions, opposite root pairs and sizes for nonsimple labels
will follow from rank one and the reflection action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

structure LocalData (P : Form I) (K G : Type v) [Field K] [Group G] where
  obtuse : P.Obtuse
  frame : Panels.Frame I (fun _ => K) G
  A : Vector I → Subgroup G
  pos : ∀ i, A (simple i) = frame.pos i
  neg : ∀ i, A (-simple i) = frame.neg i
  motion : ∀ i x, P.Root x → move (frame.axis i).s (A x) = A (P.reflect i x)
  upper : ∀ x y, P.Root x → P.Root y → P.B x y = -1 → ⁅A x,A y⁆ ≤ A (x+y)
  commute : ∀ x y, P.Root x → P.Root y → 0 ≤ P.B x y →
    ∀ g ∈ A x, ∀ h ∈ A y, Commute g h

namespace LocalData
variable (D : LocalData P K G)
abbrev R (i : I) := D.frame.axis i

def n (l : List I) := (l.map (fun i => (D.R i).s)).prod

theorem rotate (l : List I) {x : Vector I} (h : P.Root x) :
    move (D.n l) (D.A x) = D.A (P.word l x) := by
  induction l with
  | nil => exact move_one _
  | cons i l ih =>
    change move ((D.R i).s * D.n l) _ = _
    rw [move_mul,ih]
    exact D.motion i _ (P.word_root l h)

theorem unrotate (l : List I) {x : Vector I} (h : P.Root x) :
    move (D.n l)⁻¹ (D.A x) = D.A (P.word l.reverse x) := by
  have b := D.rotate l (P.word_root l.reverse h)
  rw [P.reverse_right] at b
  rw [←b,←move_mul,inv_mul_cancel,move_one]

structure Chart (x : Vector I) (R : Axis K G) : Prop where
  pos : R.pos = D.A x
  neg : R.negRoot = D.A (-x)
  step : ∀ y, P.Root y → P.B x y = -1 → move R.s (D.A y) = D.A (x+y)

def atRoot (l : List I) (i : I) : Axis K G where
  j := (MulAut.conj (D.n l)).toMonoidHom.comp (D.R i).j
  faithful := (MulAut.conj (D.n l)).injective.comp (D.R i).faithful

theorem chart (l : List I) (i : I) :
    D.Chart (P.word l (simple i)) (D.atRoot l i) := by
  have p : (D.atRoot l i).pos = move (D.n l) (D.R i).pos := by
    ext g
    constructor
    · rintro ⟨a,rfl⟩
      exact move_intro _ ((D.R i).X_mem a)
    rintro ⟨z,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  have k : (D.atRoot l i).negRoot = move (D.n l) (D.R i).negRoot := by
    ext g
    constructor
    · rintro ⟨a,rfl⟩
      exact move_intro _ ((D.R i).Y_mem a)
    rintro ⟨z,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  refine ⟨p.trans ((congrArg (move (D.n l)) (D.pos i).symm).trans (D.rotate _ (P.root i))),
    k.trans ((congrArg (move (D.n l)) (D.neg i).symm).trans
      ((D.rotate _ (P.neg (P.root i))).trans (congrArg D.A (map_neg _ _)))),?_⟩
  intro y e h
  have u : (D.atRoot l i).s = MulAut.conj (D.n l) (D.R i).s := by
    rw [Axis.s,Axis.reflection,Axis.s,Axis.reflection,map_mul,map_mul]
    rfl
  have b := P.word_pair l (simple i) (P.word l.reverse y)
  rw [P.reverse_right,h] at b
  rw [u,MulAut.conj_apply,move_mul,move_mul,D.unrotate l e,
    D.motion _ _ (P.word_root l.reverse e),D.rotate _ (P.reflect_root i (P.word_root l.reverse e)),
    Form.reflect_def,←b,neg_one_smul,sub_neg_eq_add,map_add,P.reverse_right,add_comm]

theorem axis [Fintype I] {x : Vector I} (e : P.Root x) : ∃ R, D.Chart x R := by
  obtain ⟨l,i,rfl⟩ := e.orbit D.obtuse
  exact ⟨_,D.chart _ _⟩

theorem size [Fintype I] {x : Vector I} (e : P.Root x) : Nat.card (D.A x) = Nat.card K := by
  obtain ⟨R,h⟩ := D.axis e
  rw [←h.pos,R.pos_card]

end LocalData

end QIso.Supplement.SimplyLaced
