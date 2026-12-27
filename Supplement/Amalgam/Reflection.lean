import Supplement.Amalgam.Orthogonal

/-!
# The resulting labels respect all simple reflections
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

variable [Fintype I] {x y : Vector I} {i j : I}

theorem reflect_label (b : Bool) (p : P.Pos x) (n : x ≠ simple i) :
    move (D.s i) (D.label b x) = D.label b (P.reflect i x) := by
  have u := P.strict (P.root i) p.1 n.symm
  have t : simple i ≠ -x := fun e => p.exclusive (e ▸ P.simple_pos i)
  have v := P.strict (P.root i) (P.neg p.1) t
  rw [map_neg] at v
  by_cases e : P.B (simple i) x = 0
  · rw [P.reflect_zero e,D.orthogonal b p e]
  by_cases k : P.B (simple i) x = -1
  · rw [Form.reflect_def,k,neg_one_smul,sub_neg_eq_add,add_comm x,D.extend b p k]
  have m : P.B (simple i) x = 1 := by omega
  rw [Form.reflect_def,m,one_smul,D.descend b p m]
  exact (D.realizes b (p.lower D.obtuse m)).determined.twice i

def A (x : Vector I) : Subgroup G :=
  if P.Pos x then D.label true x else D.label false (-x)

theorem positive (p : P.Pos x) : D.A x = D.label true x := if_pos p

theorem negative (p : P.Pos x) : D.A (-x) = D.label false x := by
  rw [A,if_neg p.exclusive,neg_neg]

theorem pos (i : I) : D.A (simple i) = (D.R i).pos := by
  rw [D.positive (P.simple_pos i),D.label_simple]; rfl

theorem neg (i : I) : D.A (-simple i) = (D.R i).negRoot := by
  rw [D.negative (P.simple_pos i),D.label_simple]; rfl

theorem signs (p : P.Pos x) (i : I) :
    move (D.s i) (D.A x) = D.A (P.reflect i x) ∧
    move (D.s i) (D.A (-x)) = D.A (P.reflect i (-x)) := by
  rw [map_neg]
  by_cases n : x = simple i
  · subst x
    rw [P.reflect_self,neg_neg,D.pos,D.neg]
    exact ⟨(D.R i).swapped,StringLaw.swap_back (D.R i)⟩
  have t := p.reflected D.obtuse n
  rw [D.positive p,D.negative p,D.positive t,D.negative t]
  exact ⟨D.reflect_label true p n,D.reflect_label false p n⟩

theorem motion (i : I) (x : Vector I) (r : P.Root x) :
    move (D.s i) (D.A x) = D.A (P.reflect i x) := by
  rcases r.signs D.obtuse with t|t
  · exact (D.signs t i).1
  simpa only [neg_neg] using (D.signs t i).2

end RankTwo

end QIso.Supplement.SimplyLaced
