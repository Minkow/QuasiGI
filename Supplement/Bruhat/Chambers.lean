import Supplement.Bruhat.Disjoint
import Supplement.Bruhat.Sylow
import Supplement.Panels.Outer
import Supplement.Split.Diagram

/-!
# Constructing all chamber data from root relations

Relative positions are the images of the positive group under
words in the simple reflections. The cover, descent and folding
laws follow from the preceding collection arguments.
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

variable [Fintype I] [Finite K] [Finite G] [IsSimpleGroup G]
variable {D} (C : D.roots.Cartan) (S : Shape P)
include C

omit [IsSimpleGroup G] in
theorem position (g : G) :
    ∃ b ∈ D.U.normalizer, ∃ l, move (D.n l) D.U = move (b*g) D.U := by
  obtain ⟨u,m,l,c,k,rfl⟩ := cover C g
  refine ⟨u⁻¹,le_normalizer (D.U.inv_mem m),l,?_⟩
  rw [mul_assoc u,inv_mul_cancel_left,move_mul,move_iff.mpr (D.normalizes k)]

include S

theorem chambers (p : ℕ) [CharP K p] [Fact p.Prime] :
    Nonempty (Panels.Chambers D.frame p) := by
  obtain ⟨l,w⟩ := P.longest D.obtuse
  obtain ⟨f,r⟩ := D.flip w
  refine ⟨{
    plus := D.sylow C S p
    long := D.n l
    flip := f
    disjoint := D.disjoint w S.i
    exchange := D.exchange w
    positive := D.positive
    opposite := r
    diagonal := fun i a => D.torus_normalizes (scale_mem C i a)
    fold := ?_
    positions := Set.range (fun t => move (D.n t) D.U)
    cover := position C
    reverse := ?_
    descent := ?_ }⟩
  · intro i b h
    obtain ⟨t,c,k,e⟩ := fold C i b ((normalizer C).le h)
    exact ⟨t,c,D.normalizes k,e⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨l++t,by dsimp only; rw [D.n_append,move_mul]⟩
  rintro _ ⟨t,rfl⟩ h
  exact D.descent h

theorem outer : IsSolvable (Factors.Out G) := by
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨E⟩ := chambers C S p
  exact E.outer (D.small S)

end LocalData

end QIso.Supplement.SimplyLaced
