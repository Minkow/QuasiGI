import Supplement.RootCone.Separation

/-!
# The root support test

A proposed subgroup bound for a positive commutator need
only be checked at roots higher than both inputs that satisfy
all separating inequalities.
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
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem bracket {x y : V} (a : x.pos) (b : y.pos) {M : Subgroup G}
    (u : ∀ z : V, z.pos → x.ht < z.ht → y.ht < z.ht → V.Between x y z → T.U z ≤ M) :
    ⁅T.U x,T.U y⁆ ≤ M := by
  let E := T.chart h
  let i : Positive := ⟨x,a⟩
  let j : Positive := ⟨y,b⟩
  let S := Finset.univ.filter fun z : Positive =>
    Positive.height i < Positive.height z ∧ Positive.height j < Positive.height z
  have upper : E.Upper S := by
    intro r m t k
    obtain ⟨l,n⟩ := (Finset.mem_filter.mp m).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l.trans k,n.trans k⟩
  have sub : ⁅T.U x,T.U y⁆ ≤ E.block S := by
    apply (T.upper i j).trans
    exact iSup₂_le fun z m => E.in_block (Finset.mem_filter.mpr ⟨Finset.mem_univ z,m⟩)
  apply E.constrain upper sub
  intro z t m
  obtain ⟨l,n⟩ := (Finset.mem_filter.mp t).2
  change x.ht.toNat < z.val.ht.toNat at l
  change y.ht.toNat < z.val.ht.toNat at n
  exact u z.val z.property (by omega) (by omega)
    (T.constrain h p (x := i) (y := j) (z := z) m)

end Data

end QIso.Supplement.TwoLengths
