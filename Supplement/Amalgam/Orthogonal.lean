import Supplement.Amalgam.Labels

/-!
# A simple reflection fixes the groups at orthogonal roots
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

theorem orthogonal (b : Bool) (p : P.Pos x) (k : P.B (simple i) x = 0) :
    move (D.s i) (D.label b x) = D.label b x := by
  induction x using (measure (fun t : Vector I => (ht t).toNat)).wf.induction generalizing i with
  | h x ih =>
    by_cases n : ∃ j, x = simple j
    · obtain ⟨j,rfl⟩ := n
      rw [D.label_simple,D.off k]
    push Not at n
    obtain ⟨j,t,y⟩ := p.descend D.obtuse n
    have d : i ≠ j := by rintro rfl; omega
    have l : (ht (x-simple j)).toNat < (ht x).toNat := by
      have := p.height
      rw [ht_sub,ht_simple]
      omega
    rw [D.descend b p t]
    rcases P.entries D.obtuse d with e|e
    · have a : P.B (simple i) (x-simple j) = 1 := by
        rw [map_sub,k,show P.B (simple i) (simple j) = -1 from e]; decide
      have z := y.lower D.obtuse a
      have r : P.B (simple j) (x-simple j-simple i) = 0 := by
        rw [map_sub,map_sub,t,P.base,show P.B (simple j) (simple i) = -1 from P.edge_symm e]
        decide
      have g : (ht (x-simple j-simple i)).toNat < (ht x).toNat := by
        rw [ht_sub,ht_simple]
        omega
      rw [D.descend b y a,(D.realizes b z).determined.braid e,ih _ g z r]
    have u : P.B (simple i) (x-simple j) = 0 := by rw [map_sub,k,e,sub_zero]
    rw [←move_mul,(D.commutable e).eq,move_mul,ih _ l y u]

end RankTwo

end QIso.Supplement.SimplyLaced
