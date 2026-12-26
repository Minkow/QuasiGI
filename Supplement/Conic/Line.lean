import Supplement.Conic.Cover
import Supplement.PolarIndex.Axis

/-!
# The orthogonal three-space

The perpendicular line is regular and the field has odd
order. The norm chart is the ordinary quadratic parametrization
of a conic, with no change of field.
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
variable {T : Type v} [Group T] [IsSimpleGroup T] [Finite K] [Finite V]

theorem line (dim : finrank K V = 3) (h : ∀ x, O.s.σ x = x)
    (e : T ≃* Projectivization (fullGroup O)) : SLImage T := by
  obtain ⟨P⟩ := PolarIndex.pair O dim.ge
  have l : finrank K P.part.rest = 1 := by have := P.rank; omega
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  let i : K ≃ₗ[K] P.part.rest := LinearEquiv.ofFinrankEq _ _ ((finrank_self K).trans l.symm)
  have n : O.N (i 1).val ≠ 0 := by
    intro b
    have w := (O.vanishes b).1
    exact PolarIndex.regular P.residual l (i.map_ne_zero_iff.mpr one_ne_zero) w
  obtain ⟨t,v,p⟩ := BinaryForm.polarization h n
  let D : Data P K := {
    fixed := h
    i := i
    bar := LinearEquiv.refl _ _
    invol := fun _ => rfl
    unit := rfl
    product := fun _ _ => rfl
    n := powMonoidHom 2
    origin := by simp
    norm := fun x => (sq x).symm
    m := O.N (i 1).val
    mn := n
    form := fun x => by
      change O.N (i x).val = _ * x^2
      have j : (i x).val = x • (i 1).val := congrArg Subtype.val
        (show i x = x • i 1 by rw [←map_smul,smul_eq_mul,mul_one])
      rw [j,O.homogeneous,h]
      ring
    τ := t
    tn := v
    polar := p }
  obtain ⟨w,b⟩ := (PolarIndex.odd_line P.residual l h).2
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  exact D.cover dim.ge (Or.inr (by omega)) e

end QIso.Supplement.Conic
