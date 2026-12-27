import Supplement.RankTwo.Transvections

/-!
# Characters trivial on the scalar fibres

Every nonzero vector in the complement occurs, and the zero
vector indexes the trivial character. Together they give a bound
by the full size of the complement.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankTwo
open Module Submodule Isometry Recognition
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {T : Type w} [Group T]

open FullDegree PolarPair Hyperbolic Index
variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V]
variable {X : Type w} [MulAction (Recognition.Derived O) X] {Z : Type u} [CommGroup Z]

theorem linear (hi : PolarRange O) (h : Flat O) [Finite Z] [Finite X]
    (c : PrimeLine Z) (χ : Support (group P) X Z) (a : Constant P χ.val)
    (n : χ.val ≠ 1) : Nat.card R ≤ Nat.card X := by
  obtain ⟨f,l,b,y,k,s⟩ := FullDegree.vector P hi χ.val a c n
  have choose_χ (z : R) : ∃ ψ : Support (group P) X Z, ∀ (g : group P) (v : R),
      Param P g.val v → ψ.val g = f (O.B z.val v.val) := by
    by_cases u : z = 0
    · obtain ⟨x,_⟩ := χ.property
      refine ⟨⟨1,x,fun _ _ => rfl⟩,fun _ v _ => ?_⟩
      have j : f 0 = 1 := mul_left_cancel
        (show f 0 * f 0 = f 0 * 1 by rw [←l,zero_add,mul_one])
      rw [u,Submodule.coe_zero,O.B.zero_left,j]
      rfl
    obtain ⟨g,r,t,e⟩ := complement P hi h u k
    exact relocate P χ (f := f) (y := y) (z := z) s r t e
  choose j e using choose_χ
  have inj : Function.Injective j := by
    intro z w u
    apply FullDegree.separates P.residual l b
    intro v
    obtain ⟨g,r⟩ := exists_param_range P hi v
    exact (e z g v r).symm.trans (u ▸ e w g v r)
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  exact (Nat.card_le_card_of_injective j inj).trans (support_bound (group P) X c)

end QIso.Supplement.RankTwo
