import Supplement.RootBrackets.Neighbor

/-!
# Three equivalent commutation relations

The short reflection sends (C,E) to (D,B). The long
reflection sends (C,E) to (A,Z).
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open Multiplicative

variable [Algebra F K] {L : Edge F K} {C : Coroots L G}
variable {P : Coordinates K F G} {i : Bool}
namespace Apartment
variable (S : Apartment P)
include S
variable [Finite G]

theorem ce_iff_bd :
    (∀ x y, Commute (P.C x) (P.E y)) ↔ ∀ x y, Commute (P.B x) (P.D y) := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  rw [←CommuteSubgroups.ranges o.second (o.e R),←CommuteSubgroups.ranges o.b (o.d R)]
  constructor
  · intro h
    have m := h.turn (C.turn (!i))
    rw [R.right_turn i (by decide : 1 < 5),R.right_turn i (by decide : 4 < 5)] at m
    exact m.symm
  intro h
  have m := h.turn (C.turn (!i))
  rw [R.right_turn i (by decide : 0 < 5),R.right_turn i (by decide : 3 < 5)] at m
  exact m.symm

theorem az_of_ce (h : ∀ x y, Commute (P.C x) (P.E y)) :
    ∀ x y, Commute (P.A x) (P.Z y) := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m := ((CommuteSubgroups.ranges o.second (o.e R)).mpr h).turn (C.turn i)
  rw [R.left_turn i (by decide : 0 < 1) (by decide),R.left_turn i (by decide : 0 < 4) (by decide)] at m
  exact (CommuteSubgroups.ranges (o.a R) o.third).mp m

theorem ce_coeff (x : K) (y : F) :
    ∃ d z, ⁅P.C x, P.E y⁆ = P.D d * P.Z z := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m := commutator_le.mp (R.internal i (by decide : 1 < 4) (by decide))
    _ (at_root o.second x) _ (at_root (o.e R) y)
  obtain ⟨d,u,z,v,h⟩ := R.collect_segment i (by decide : 2 < 4) (by decide) m
  rw [C.single i 3] at u
  obtain ⟨a,rfl⟩ := show d ∈ Set.range P.D by rw [o.d R]; exact u
  obtain ⟨b,rfl⟩ := show z ∈ Set.range P.Z by rw [o.third]; exact v
  exact ⟨a,b,h.symm⟩

theorem bz_coeff (x y : F) : ∃ c, ⁅P.B x,P.Z y⁆ = P.C c := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m := R.internal i (by decide : 0 < 2) (by decide)
  rw [C.single i 1] at m
  exact (show ⁅P.B x,P.Z y⁆ ∈ Set.range P.C by
    rw [o.second]; exact commutator_le.mp m _ (at_root o.b x) _ (at_root o.third y)).imp fun _ e => e.symm

theorem cd_coeff (x y : K) : ∃ z, ⁅P.C x,P.D y⁆ = P.Z z := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m := R.internal i (by decide : 1 < 3) (by decide)
  rw [C.single i 2] at m
  exact (show ⁅P.C x,P.D y⁆ ∈ Set.range P.Z by
    rw [o.third]; exact commutator_le.mp m _ (at_root o.second x) _ (at_root (o.d R) y)).imp fun _ e => e.symm

theorem ez_coeff (x y : F) : ∃ d, ⁅P.E x,P.Z y⁆ = P.D d := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  have m := R.internal i (by decide : 2 < 4) (by decide)
  rw [C.single i 3,Subgroup.commutator_comm] at m
  exact (show ⁅P.E x,P.Z y⁆ ∈ Set.range P.D by
    rw [o.d R]; exact commutator_le.mp m _ (at_root (o.e R) x) _ (at_root o.third y)).imp fun _ e => e.symm

end Apartment

end QIso.Supplement.Hexagon
