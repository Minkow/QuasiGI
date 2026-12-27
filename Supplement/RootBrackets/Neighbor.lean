import Supplement.RootCoordinates.Action
import Supplement.RootIntervals.Coefficient

/-!
# Commuting neighbors and the two simple reflections

We use conjugacy of entire subgroups when transporting
commutativity. Parameter signs enter only when computing an
actual commutator.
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

omit S [Finite G] in
theorem at_root {X : Type v} {f : X → G} {H : Subgroup G}
    (e : Set.range f = ↑H) (x : X) : f x ∈ H := by
  change f x ∈ (↑H : Set G)
  rw [←e]
  exact Set.mem_range_self x

theorem BC (x : F) (y : K) : Commute (P.B x) (P.C y) := by
  obtain ⟨_,_,i,R,o⟩ := S.placed
  exact (CommuteSubgroups.ranges o.b o.second).mp (R.consecutive i (by decide : 0+1 < 6)) x y

theorem CZ (x : K) (y : F) : Commute (P.C x) (P.Z y) := by
  obtain ⟨_,_,i,R,o⟩ := S.placed
  exact (CommuteSubgroups.ranges o.second o.third).mp (R.consecutive i (by decide : 1+1 < 6)) x y

theorem ZD (x : F) (y : K) : Commute (P.Z x) (P.D y) := by
  obtain ⟨_,_,i,R,o⟩ := S.placed
  exact (CommuteSubgroups.ranges o.third (o.d R)).mp (R.consecutive i (by decide : 2+1 < 6)) x y

theorem DE (x : K) (y : F) : Commute (P.D x) (P.E y) := by
  obtain ⟨_,_,i,R,o⟩ := S.placed
  exact (CommuteSubgroups.ranges (o.d R) (o.e R)).mp (R.consecutive i (by decide : 3+1 < 6)) x y

theorem EA (x : F) (y : K) : Commute (P.E x) (P.A y) := by
  obtain ⟨_,_,i,R,o⟩ := S.placed
  exact (CommuteSubgroups.ranges (o.e R) (o.a R)).mp (R.consecutive i (by decide : 4+1 < 6)) x y

theorem bz_iff_ez :
    (∀ x y, Commute (P.B x) (P.Z y)) ↔ ∀ x y, Commute (P.E x) (P.Z y) := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  rw [←CommuteSubgroups.ranges o.b o.third,←CommuteSubgroups.ranges (o.e R) o.third]
  constructor
  · intro h
    have m := h.turn (C.turn (!i))
    rw [R.right_turn i (by decide : 0 < 5),R.right_turn i (by decide : 2 < 5)] at m
    exact m
  intro h
  have m := h.turn (C.turn (!i))
  rw [R.right_turn i (by decide : 4 < 5),R.right_turn i (by decide : 2 < 5)] at m
  exact m

theorem cd_iff_ad :
    (∀ x y, Commute (P.C x) (P.D y)) ↔ ∀ x y, Commute (P.A x) (P.D y) := by
  obtain ⟨_,C,i,R,o⟩ := S.placed
  rw [←CommuteSubgroups.ranges o.second (o.d R),←CommuteSubgroups.ranges (o.a R) (o.d R)]
  constructor
  · intro h
    have m := h.turn (C.turn i)
    rw [R.left_turn i (by decide : 0 < 1) (by decide),R.left_turn i (by decide : 0 < 3) (by decide)] at m
    exact m
  intro h
  have m := h.turn (C.turn i)
  rw [R.left_turn i (by decide : 0 < 5) (by decide),R.left_turn i (by decide : 0 < 3) (by decide)] at m
  exact m

end Apartment

end QIso.Supplement.Hexagon
