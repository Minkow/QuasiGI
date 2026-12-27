import Supplement.Recognition.Sections
import Supplement.RankTwo.Coefficients

/-!
# Counting singular points in a plane through a nonperpendicular pair
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

variable {O : Model K V} {X Y : PolarPoint O}

theorem normalized (h : ¬ Orth X Y) :
    ∃ P : Pair O, P.u ∈ X.line ∧ P.v ∈ Y.line := by
  have n : O.B Y.vec X.vec ≠ 0 := fun k => h (Orth.flip k)
  let a := (O.B Y.vec X.vec)⁻¹
  have s := X.good.scale a
  have b : O.B Y.vec (a • X.vec) = 1 := by rw [O.B.scale]; exact inv_mul_cancel₀ n
  exact ⟨⟨_,_,s.1,Y.good.1,b,s.2,Y.good.2⟩,X.line.smul_mem a X.mem,Y.mem⟩

theorem width_count (h : ¬ Orth X Y) : Nat.card (SectionPts X Y) = width O := by
  obtain ⟨P,u,v⟩ := normalized h
  rw [section_card (pair_nz P).1 (pair_nz P).2 u v (nonorth_ne h)]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (admissible_iff (X.singular u) (Y.singular v) P.vu))

variable {L W : Type w} [Field L] [AddCommGroup W] [Module L W] {D : Model L W}
  [Finite K] [Finite V] [Finite L] [Finite W] (hi : 9 ≤ finrank K V) (hj : 9 ≤ finrank L W)
  {f : PolarPoint O ≃ PolarPoint D} (h : Collineation f)

include hi hj h

theorem Collineation.count (X Y : PolarPoint O) :
    Nat.card (SectionPts X Y) = Nat.card (SectionPts (f X) (f Y)) :=
  Nat.card_congr (f.subtypeEquiv fun Z =>
    and_congr (h.between (by omega) (by omega) X Y Z) (not_congr f.injective.eq_iff.symm))

theorem Collineation.field : Nat.card K = Nat.card L := by
  obtain ⟨X⟩ := has_points hi O
  obtain ⟨Y,n,k⟩ := adjacent hi X
  have e := h.count hi hj X Y
  rwa [orth_card n k,orth_card (f.injective.ne n) ((h X Y).mp k)] at e

theorem Collineation.width_eq : width O = width D := by
  obtain ⟨X⟩ := has_points hi O
  obtain ⟨Y,n⟩ := opposite X
  have e := h.count hi hj X Y
  rwa [width_count n,width_count (mt (h X Y).mpr n)] at e

end QIso.Supplement.Recognition
