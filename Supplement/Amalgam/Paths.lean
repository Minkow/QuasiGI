import Supplement.Amalgam.Generated
import Supplement.Amalgam.Diamond

/-!
# Growing a positive root one vertex at a time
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

inductive Path (b : Bool) : Vector I → Subgroup G → Prop where
  | start (i : I) : Path b (simple i) (D.U i b)
  | step (i : I) {x : Vector I} {H : Subgroup G} (p : P.Pos x)
      (u : P.B (simple i) x = -1) (path : Path b x H) :
      Path b (simple i+x) (move (D.s i) H)

variable {D}
variable {b : Bool} {x y : Vector I} {H L : Subgroup G}

theorem Path.determined (r : D.Path b x H) : D.Determined H := by
  induction r with
  | start i => exact D.initial _ _
  | step i _ _ _ ih => exact ih.moved i

theorem Path.last (f : D.Path b x H) (n : ∀ i, x ≠ simple i) :
    ∃ i y L, x = simple i+y ∧ P.Pos y ∧ P.B (simple i) y = -1 ∧
      D.Path b y L ∧ H = move (D.s i) L := by
  cases f with
  | start i => exact (n i rfl).elim
  | step i p u r => exact ⟨i,_,_,rfl,p,u,r,rfl⟩

variable [Fintype I]

theorem Path.simple_value (f : D.Path b x H) {i : I} (e : x = simple i) : H = D.U i b := by
  cases f with
  | start j =>
    have k : i = j := by
      by_contra n
      have h := congrFun e i
      rw [simple_other n,simple_self] at h
      exact zero_ne_one h
    rw [k]
  | step j p _ _ => exact ((P.simple_pos j).indecomposable p i e).elim

theorem path_exists (D : RankTwo P K G) (b : Bool) (p : P.Pos x) : ∃ H, D.Path b x H := by
  refine Form.Pos.induction D.obtuse (q := fun y => ∃ H, D.Path b y H) ?_ ?_ p
  · exact fun i => ⟨_,.start i⟩
  rintro i y t k ⟨V,h⟩
  exact ⟨_,.step i t k h⟩

end RankTwo

end QIso.Supplement.SimplyLaced
