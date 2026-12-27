import Supplement.RankTwo.Separate

/-!
# A product bound for the supported characters

Each residual direction supplies a companion. The central
restrictions separate their translates by all nonzero scalars.
Counting the product recovers the full residual size minus one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic Index
variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V]
variable {X : Type w} [MulAction (Recognition.Derived O) X] {Z : Type u} [CommGroup Z]
open SmallDegree

theorem product (hi : PolarRange O) (h : Flat O) (q : 2 < Nat.card K)
    (c : (2 : K) = 0) [Finite Z] [Finite X] (r : PrimeLine Z)
    (χ : Support (group P) X Z) (n : ¬ Constant P χ.val) :
    Nat.card R ≤ 1 + Nat.card X := by
  have f (x : Kˣ × SmallDegree.Family P χ) : ∃ ζ : Support (group P) X Z,
      ∀ g, ζ.val g = x.2.val.val (act P h x.1 g) := by
    obtain ⟨ζ,l⟩ := pull (H := group P) (torus P h x.1) (normalizes P h x.1) x.2.val
    exact ⟨ζ,fun g => l g _ rfl⟩
  choose z l using f
  have i : Function.Injective z := by
    rintro ⟨a,ψ⟩ ⟨b,φ⟩ m
    have e (g : group P) : ψ.val.val (act P h a g) = φ.val.val (act P h b g) :=
      (l (a,ψ) g).symm.trans ((congrArg (fun ξ : Support (group P) X Z => ξ.val g) m).trans
        (l (b,φ) g))
    have k := apart P hi h q c n ψ φ e
    subst b
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    apply MonoidHom.ext
    intro j
    obtain ⟨g,rfl⟩ := onto P h a j
    exact e g
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  have j := (Nat.card_le_card_of_injective z i).trans (support_bound (group P) X r)
  rw [Nat.card_prod,Nat.card_units] at j
  exact (family_size P hi χ (new_label P hi h q χ n)).trans (Nat.add_le_add_left j _)

end QIso.Supplement.RankTwo
