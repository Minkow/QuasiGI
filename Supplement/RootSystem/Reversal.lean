import Supplement.RootSystem.Signs

/-!
# A reversal specified on only the positive simple groups

A transported pair with its first member equal to a negative
simple group has a forced second member. This gives exchange
of the two chambers without an order assumption on the lift.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

def Reverses (P : Frame I K G) (l : List I) (f : Equiv.Perm I) : Prop :=
  ∀ i, move (word P l) (P.pos i) = P.neg (f i)

namespace Chart
variable (D : Chart P R) [∀ i, Finite (K i)] (p : ℕ) [∀ i, CharP (K i) p]

theorem separate (x : R) {H : Subgroup G} (a : IsPGroup p H) (m : D.A x ≤ H) :
    ¬D.Z x ≤ H := by
  revert H
  refine D.reduce (m := fun y => ∀ {H : Subgroup G}, IsPGroup p H → D.A y ≤ H →
    ¬D.Z y ≤ H) ?_ ?_ x
  · intro i
    rw [D.plus,D.minus]
    exact fun h m => exclusive p h i m
  intro y i n ih H a m b
  have d : IsPGroup p (move (P.axis i).s H) :=
    a.map (MulAut.conj (P.axis i).s).toMonoidHom
  exact ih d ((D.upper i y n).ge.trans (move_le _ m))
    ((D.lower i y n).ge.trans (move_le _ b))

variable [Fintype R] [Finite G]
include p

theorem unique {x : R} {i : I} (e : D.Z x = P.neg i) : x = D.base i := by
  by_contra h
  have k := D.lower i x h
  rw [e,Frame.neg,StringLaw.swap_back] at k
  exact D.separate p (D.step i x) (D.primary p) (D.root _) (k.ge.trans (D.positive i))

variable {l : List I} {f : Equiv.Perm I} (r : Reverses P l f)
include r D

theorem reverse_pair (i : I) : move (word P l) (P.neg i) = P.pos (f i) := by
  obtain ⟨π,h⟩ := D.permutes l
  have b := h (D.base i)
  unfold paired at b
  rw [D.plus,D.minus,r i] at b
  rcases b with ⟨e,_⟩|⟨e,d⟩
  · exact (D.impossible p (f i) (e.le.trans (D.root _))).elim
  rwa [D.unique p e.symm,D.plus] at d

theorem exchange : move (word P l) (move (word P l) D.U) = D.U := by
  rw [←move_mul,←append]
  apply move_iff.mpr
  apply D.torus_normalizes
  apply D.certified p
  intro i
  obtain ⟨j,rfl⟩ := f.surjective i
  obtain ⟨k,rfl⟩ := f.surjective j
  have a := move_le (word P l) (move_le (word P l) (show P.pos k ≤ D.U from D.positive k))
  rwa [r k,D.reverse_pair p r (f k),←move_mul,←append] at a

end Chart

end QIso.Supplement.RootSystem
