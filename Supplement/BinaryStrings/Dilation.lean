import Supplement.BinaryStrings.Array

/-!
# The scalar action on the array

The long-end diagonal scales the center. The other entries
remain entries because their parameters cover the whole
root group on each side.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.TwoLengths
open Hexagon Subgroup SimplyLaced
universe u v w

open CentralCoordinates
open Node ShortPair Multiplicative
variable {F G : Type v} [Field F] [Group G] {P : Frame F F G}
namespace Data.Family
variable {T : Data P} (r : T.Family) (s : Split P)
  [CharP F 2] [Finite F] [Finite G] [IsSimpleGroup G]

theorem preserves (a : Fˣ) :
    ∀ x ∈ (r.coords s).entries, MulAut.conj ((P.axis A).scale a) x ∈ (r.coords s).entries := by
  have k {x : V} (m : x.pos) {g : G} (t : g ∈ T.U x) :
      MulAut.conj ((P.axis A).scale a) g ∈ T.U x :=
    ((T.chart s.weights).fixes ⟨_,m⟩ ((T.chart s.weights).scale A a)).le (move_intro _ t)
  rintro _ (⟨t,rfl⟩|⟨i,t,rfl|rfl⟩)
  · exact Or.inl ⟨a*t,(r.scale a t).symm⟩
  · obtain ⟨u,h⟩ := r.y_full s i (k (ShortPair.y i).pos (r.y_mem s i t))
    exact Or.inr ⟨i,u,Or.inl h.symm⟩
  obtain ⟨u,h⟩ := r.x_full s i (k (ShortPair.x i).pos (r.x_mem s i t))
  exact Or.inr ⟨i,u,Or.inr h.symm⟩

end Data.Family

end QIso.Supplement.TwoLengths
