import Supplement.Outer.Linear

/-!
# Outer automorphisms for the split four-space

An index bound of two for the semilinear subgroup suffices.
The argument allows an automorphism interchanging the two
types of stabilizers.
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

def Image (G : Type v) [Group G] : Prop :=
  ∃ (K V : Type v) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : Finite V) (O : Model K V),
    finrank K V = 4 ∧ LowPolar.SplitCase O ∧ 2 < Nat.card K ∧
      Nonempty (G ≃* Projectivization (fullGroup O))

variable [Finite K] [Finite V]

theorem index (d : finrank K V = 4) (s : LowPolar.SplitCase O) (q : 2 < Nat.card K) :
    (Faces.semi O).index ≤ 2 := by
  simpa only [if_pos d] using Faces.index_range (O := O) (.inr ⟨d,s,q⟩)

omit [Finite K] [Finite V] in
theorem Image.outer {G : Type v} [Group G] (a : Image G) : IsSolvable (Factors.Out G) := by
  obtain ⟨K,V,_,_,_,_,_,O,d,s,q,⟨e⟩⟩ := a
  letI := Implementer.finiteLinear K V
  apply Outer.transport e.symm
  refine ⟨5,Outer.polar_series O (.inr ⟨d,s,q⟩) (j := 2) ?_⟩
  exact fun _ m => Faces.second _ ((index d s q).trans (by decide)) m

end QIso.Supplement.RankTwo
