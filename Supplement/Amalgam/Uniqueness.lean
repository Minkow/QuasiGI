import Supplement.Amalgam.Paths
import Supplement.Amalgam.Braid

/-!
# Root subgroups are independent of the path

Distinct adjacent final steps force a height-two root. In the
orthogonal case the two paths can end at a common lower root
followed by the two commuting reflections in either order.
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

variable [Fintype I] {D}
variable {b : Bool} {x y : Vector I} {H L : Subgroup G}

private theorem shorter {i : I} (p : P.Pos y) (e : x = simple i+y) :
    (ht y).toNat < (ht x).toNat := by
  have k := p.height
  rw [e,ht_add,ht_simple]
  omega

theorem Path.unique (f : D.Path b x H) (g : D.Path b x L) : H = L := by
  induction x using (measure (fun t : Vector I => (ht t).toNat)).wf.induction generalizing H L with
  | h x ih =>
    by_cases n : ∃ i, x = simple i
    · obtain ⟨i,e⟩ := n
      exact (f.simple_value e).trans (g.simple_value e).symm
    push Not at n
    obtain ⟨i,y,A,m,r,u,p,rfl⟩ := f.last n
    obtain ⟨j,z,B,k,t,v,q,rfl⟩ := g.last n
    have h := m.symm.trans k
    by_cases d : i = j
    · subst j
      obtain rfl := add_left_cancel h
      exact congrArg _ (ih y (shorter r m) p q)
    rcases P.diamond D.obtuse d r t u v h with ⟨e,a,c⟩|⟨e,w,s,a,c,hj,hi⟩
    · rw [p.simple_value a,q.simple_value c,(D.exchange e b).1,
        (D.exchange (P.edge_symm e) b).1,commutator_comm]
    obtain ⟨V,l⟩ := D.path_exists b s
    have fj : D.Path b y (move (D.s j) V) := by rw [a]; exact .step j s hj l
    have fi : D.Path b z (move (D.s i) V) := by rw [c]; exact .step i s hi l
    rw [ih y (shorter r m) p fj,ih z (shorter t k) q fi,←move_mul,←move_mul,(D.commutable e).eq]

end RankTwo

end QIso.Supplement.SimplyLaced
