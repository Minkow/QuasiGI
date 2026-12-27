import Supplement.BinaryStrings.ShortSide
import Supplement.BinaryStrings.Separation
import Supplement.ShortPairs.Sides

/-!
# Two ordinary short strings

The simple rank-one string lemma applies to the two
nontrivial steps. A functional halfway between their
transverse coordinates gives the required disjointness.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open Node
namespace V

structure CStep (x y : V) : Prop where
  base : x.Layer
  top : y.Layer
  zero : x.u = 0
  source : x.v = 0 ∧ x.w = 1 ∨ x.v = -1 ∧ x.w = 0
  exchange : s C x = y

namespace CStep
variable {x y : V} (e : CStep x y)
include e

theorem coordinates : y.u = 0 ∧ y.v = x.v + 1 ∧ y.w = x.w - 1 := by
  have a := e.zero
  have b := e.source
  rw [←e.exchange]
  simp only [u,v,w,s] at a b ⊢
  omega

theorem different : ¬Opposite y x := by
  rintro ⟨_,k,l⟩
  have a := e.coordinates
  omega

theorem next {z : V} (h : z.pos) (t : x.ht < z.ht) (b : Between (V.e C) x z) : z = y := by
  obtain ⟨j,k,l,m,_⟩ := over_short e.base e.zero h t b
  obtain ⟨p,q,r⟩ := e.coordinates
  exact determine (j.trans e.top.first.symm) (k.trans p.symm) (l.trans q.symm) (m.trans r.symm)

theorem stop {z : V} (h : z.pos) (t : y.ht < z.ht) (b : Between (V.e C) y z) : False := by
  have i := e.source
  obtain ⟨p,q,r⟩ := e.coordinates
  have k := over_short e.top p h t b
  omega

end CStep
end V

variable {F K G : Type v} [Field F] [Field K] [Group G]
namespace Data
variable {P : Frame F K G} (T : Data P) (h : Multipliers P)
  [Finite G] [IsSimpleGroup G] [Finite F] [Finite K] (p : ℕ) [CharP F p] [CharP K p]
include h p

theorem single {x y : V} (e : V.CStep x y) :
    StringPair (F := K) (P.axis C) (T.U x) (T.U y) := by
  have k : (P.axis C).pos = T.U (V.e C) := (T.pos C).symm
  have v : move (P.axis C).s (T.U x) = T.U y :=
    (T.action C _ e.base.pos.1).trans (congrArg T.U e.exchange)
  have n : move (P.axis C).s (T.U y) = T.U x := by
    rw [T.action C _ e.top.pos.1,←e.exchange,V.twice]
  refine ⟨?_,T.off h p e.top e.base e.different,?_,?_,v,n,?_⟩
  · let f := V.measure (-(2*x.v+1)) 0 2 0
    have d : 0 < f.eval y := by
      unfold f
      rw [V.read,e.top.first,e.coordinates.2.1]
      omega
    have l : f.eval x < 0 := by unfold f; rw [V.read,e.base.first]; omega
    have w := T.cut h p e.top.pos e.top.pos e.base.pos f d d l
    rwa [sup_idem] at w
  · rw [commutator_comm,k]
    apply eq_bot_iff.mpr
    apply T.bracket h p (V.simple C) e.top.pos
    exact fun _ b _ t i => (e.stop b t i).elim
  · rw [k]
    apply T.bracket h p (V.simple C) e.base.pos
    intro z b _ t i
    rw [e.next b t i]
  exact fun a => (T.chart h).fixes ⟨_,e.top.pos⟩ ((T.chart h).scale C a)

end Data

end QIso.Supplement.TwoLengths
