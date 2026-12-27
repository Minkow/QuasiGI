import Supplement.Split.Parameter
import Supplement.Lattice.Partners

/-!
# A scalar for one side of a commutator

For a pair summing to z, a third direction supplies a diagonal
element fixing the second group and acting with the same weight
on the first group and the group at z. This recovers linearity
without assuming a formula for any commutator.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] [Finite K] {D} (C : D.roots.Cartan)
variable {x y z : Vector I} {R T : Axis K G}
include C

theorem pointwise {a : Kˣ} {g : G} (p : D.Acts x a g) (r : P.Root y)
    (k : P.B y x = 0) (h : G) (m : h ∈ D.A y) : MulAut.conj g h = h := by
  obtain ⟨S,t⟩ := parameter C r
  rw [←t.pos] at m
  obtain ⟨b,rfl⟩ := m
  rw [t.acts x a g p,k,zpow_zero,Units.val_one,one_mul]

theorem linear (e : P.Root z) (n : 3 ≤ (P.near z).card)
    (m : x ∈ P.near z) (k : y ∈ P.near z)
    (u : D.Parameter x R) (v : D.Parameter z T) (h : G) (b : h ∈ D.A y) :
    ∃ c : K, ∀ t : K, ⁅R.X t,h⁆ = T.X (t*c) := by
  obtain ⟨r,_⟩ := P.mem_near.mp m
  obtain ⟨s,_⟩ := P.mem_near.mp k
  by_cases f : x+y = z
  · have a := D.upper _ _ r s (P.paired m f)
      (commutator_mem_commutator (show R.X 1 ∈ D.A x from u.pos ▸ R.X_mem 1) b)
    rw [f,←v.pos] at a
    obtain ⟨c,l⟩ := a
    refine ⟨c,?_⟩
    intro t
    by_cases p : t = 0
    · simp [p]
    obtain ⟨d,j,q⟩ := P.transversal e k n
    have g := (P.mem_near.mp j).2
    have w : P.B x d = 1 := by
      have z' := g
      rwa [←f,map_add P.B,AddMonoidHom.add_apply,q,add_zero] at z'
    obtain ⟨a,hg⟩ := Acts.realize C (P.mem_near.mp j).1 (Units.mk0 t p)
    have o := congrArg (MulAut.conj a) l
    rw [map_commutatorElement,u.acts _ _ _ hg,v.acts _ _ _ hg,pointwise C hg s q _ b,
      g,w,zpow_one,Units.val_mk0,mul_one] at o
    exact o.symm
  refine ⟨0,fun t => ?_⟩
  rw [mul_zero,T.zero,commutatorElement_eq_one_iff_commute]
  exact D.commute _ _ r s (P.apart e m k f) _ (u.pos ▸ R.X_mem t) h b

end LocalData

end QIso.Supplement.SimplyLaced
