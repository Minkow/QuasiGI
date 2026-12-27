import Supplement.BinaryStrings.Array

/-!
# The abelian parameter array and the long directions

All mixed brackets vanish by the length obstruction.
The two matched short directions also commute by the
zero polarization, even over the binary field.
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

theorem coordinates_commute : (r.coords s).Abelian := by
  let L := r.blocks (Coefficient.split s) 2
  have k (i j : Slot) (x y : F) : Commute (L.x i x) (L.y j y) := by
    by_cases e : i = j
    · subst j
      exact StringLaw.quiet (T.transport_zero s (word i)) (r.x_mem s i x) (r.y_mem s i y)
    exact L.off _ _ e x y
  rintro _ (⟨x,rfl⟩|⟨i,x,rfl|rfl⟩) _ (⟨y,rfl⟩|⟨j,y,rfl|rfl⟩)
  · exact ((Commute.all (ofAdd x) (ofAdd y)).map r.line).eq
  · exact (L.centralY j y (ofAdd x)).symm.eq
  · exact (L.centralX j y (ofAdd x)).symm.eq
  · exact (L.centralY i x (ofAdd y)).eq
  · exact (L.right i j x y).eq
  · exact (k j i y x).symm.eq
  · exact (L.centralX i x (ofAdd y)).eq
  · exact (k i j x y).eq
  exact (L.left i j x y).eq

theorem long_x (i : LongPair.Index) (x : F) :
    ∀ z ∈ (r.coords s).entries, Commute (r.pairs.x i x) z := by
  have k := r.apart_long (Coefficient.split s) 2
  rintro _ (⟨t,rfl⟩|⟨j,t,rfl|rfl⟩)
  · exact r.pairs.centralX i x (ofAdd t)
  · exact k.xy i j x t
  exact k.xx i j x t

theorem long_y (i : LongPair.Index) (x : F) :
    ∀ z ∈ (r.coords s).entries, Commute (r.pairs.y i x) z := by
  have k := r.apart_long (Coefficient.split s) 2
  rintro _ (⟨t,rfl⟩|⟨j,t,rfl|rfl⟩)
  · exact r.pairs.centralY i x (ofAdd t)
  · exact k.yy i j x t
  exact k.yx i j x t

end Data.Family

end QIso.Supplement.TwoLengths
