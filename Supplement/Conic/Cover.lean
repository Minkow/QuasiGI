import Supplement.Conic.Image
import Supplement.LinearPair.Derived

/-!
# A special linear cover of the simple central quotient

Perfection puts the lifted group inside the commutator group.
Over a base field with a nontrivial unit the two sets of shears
can instead be lifted directly into that group. This second
argument includes the ternary conic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Conic
open Module Submodule Subgroup Polar Isometry PolarPair
open Recognition SmallRank Hyperbolic
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O}
  {F : Type v} [Field F] [Algebra K F]

namespace Data
variable (D : Data P F)

open Separation Clifford
variable [Finite K] [Finite V] [Finite F] {T : Type v} [Group T] [IsSimpleGroup T]

include D in
omit [Finite V] [Finite F] in
theorem units (q : 2 < Nat.card K) : 1 < Nat.card (LowPolar.fixedUnits O.s) := by
  let j (x : K) : {x : K // O.s.σ x = x} := ⟨x,D.fixed x⟩
  have i : Function.Injective j := fun _ _ e => congrArg Subtype.val e
  have r := (Nat.card_le_card_of_injective j i).trans (LowPolar.from_fixed O.s)
  omega

include D in
theorem cover (dim : 3 ≤ finrank K V) (b : 3 < Nat.card F ∨ 2 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) : SLImage T := by
  rcases b with a|a
  · have x : Singular O P.u := ⟨P.uu,P.qu⟩
    have y : Singular O P.v := ⟨P.vv,P.qv⟩
    obtain ⟨f,m,r⟩ := D.all (H := fullGroup O) le_rfl (fun t => translation x (D.first t))
      (fun t => translation y (by rw [down,O.B.scale,D.second,mul_zero]))
    have h : Perfect (⊤ : Subgroup (SpecialLinearGroup (Fin 2) F)) := SL.derived (Or.inr a)
    have k := h.image f
    rw [←MonoidHom.range_eq_map] at k
    have j : f.range ≤ Recognition.Derived O :=
      k.symm.le.trans (commutator_mono m m)
    exact RankOne.linear_cover (Or.inl dim) e f (fun x => j ⟨x,rfl⟩) r
  have w := D.units a
  obtain ⟨f,m,r⟩ := D.all (Recognition.inside O)
    (fun t => SmallRank.slide P w (D.first t) (D.second t))
    (fun t => SmallRank.slide (SmallRank.reverse P) w
      (by change O.B P.v _ = 0; rw [down,O.B.scale,D.second,mul_zero])
      (by change O.B ((-O.s.η) • P.u) _ = 0
          rw [down,O.B.scale_left,O.B.scale,D.first,mul_zero,mul_zero]))
  exact RankOne.linear_cover (Or.inl dim) e f (fun x => m ⟨x,rfl⟩) r

end Data
end QIso.Supplement.Conic
