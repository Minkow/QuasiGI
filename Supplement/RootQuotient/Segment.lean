import Supplement.RootBrackets.Neighbor

/-!
# The inner three terms in short-root order

With A first the sequence is A, E, D, Z, C, B.
We retain the E-coordinate modulo the subgroup generated
by D, Z and C.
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
namespace Orientation
variable (o : Orientation P C i) (R : Relations C) [Finite G]
include o R
open Apartment

omit R [Finite G] in
theorem a0 : Set.range P.A = ↑(C.root (!i) 0) := o.baseA

theorem z3 : Set.range P.Z = ↑(C.root (!i) 3) := by
  rw [o.third,R.reverse i (by decide : 2 < 6)]

theorem c4 : Set.range P.C = ↑(C.root (!i) 4) := by
  rw [o.second,R.reverse i (by decide : 1 < 6)]

theorem b5 : Set.range P.B = ↑(C.root (!i) 5) := by
  rw [o.b,R.reverse i (by decide : 0 < 6)]

theorem preserve (g : G)
    (d : ∀ t, MulAut.conj g (P.D t) ∈ C.segment (!i) 2 5)
    (z : ∀ t, MulAut.conj g (P.Z t) ∈ C.segment (!i) 2 5)
    (c : ∀ t, MulAut.conj g (P.C t) ∈ C.segment (!i) 2 5)
    {x : G} (h : x ∈ C.segment (!i) 2 5) :
    MulAut.conj g x ∈ C.segment (!i) 2 5 := by
  suffices v : C.segment (!i) 2 5 ≤ (C.segment (!i) 2 5).comap (MulAut.conj g).toMonoidHom from v h
  apply C.segment_le
  intro j a b y r
  rcases show j = 2 ∨ j = 3 ∨ j = 4 by omega with rfl|rfl|rfl
  · obtain ⟨t,rfl⟩ := show y ∈ Set.range P.D by rw [o.fourth]; exact r
    exact d t
  · obtain ⟨t,rfl⟩ := show y ∈ Set.range P.Z by rw [o.z3 R]; exact r
    exact z t
  obtain ⟨t,rfl⟩ := show y ∈ Set.range P.C by rw [o.c4 R]; exact r
  exact c t

omit R [Finite G] in
theorem mem_D (x : K) : P.D x ∈ C.segment (!i) 2 5 :=
  C.member (by decide : 2 ≤ 2) (by decide) (at_root o.fourth x)

theorem mem_Z (x : F) : P.Z x ∈ C.segment (!i) 2 5 :=
  C.member (by decide : 2 ≤ 3) (by decide) (at_root (o.z3 R) x)

theorem mem_C (x : K) : P.C x ∈ C.segment (!i) 2 5 :=
  C.member (by decide : 2 ≤ 4) (by decide) (at_root (o.c4 R) x)

theorem preserve_weight {g : G} {a : Kˣ} {b : Fˣ} (w : Weights P a b g)
    {x : G} (h : x ∈ C.segment (!i) 2 5) : MulAut.conj g x ∈ C.segment (!i) 2 5 :=
  o.preserve R g (fun t => by rw [w.d]; exact o.mem_D _)
    (fun t => by rw [w.z]; exact o.mem_Z R _) (fun t => by rw [w.c]; exact o.mem_C R _) h

end Orientation

end QIso.Supplement.Hexagon
