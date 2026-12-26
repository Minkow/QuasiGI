import Supplement.SmallDegree.Constant

/-!
# Additive subgroups at a single level

In dimension three an additive subgroup larger than the field
cannot be concentrated on a single level away from zero. In the
exceptional zero-level case take its linear span only after
proving all pairings vanish.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

variable [Finite K] [Finite V]

omit [Finite K] in
theorem span_size (A : AddSubgroup V) :
    Nat.card A ≤ Nat.card (span K (A : Set V)) :=
  Nat.card_le_card_of_injective
    (fun a => ⟨a.val,subset_span (s := (A : Set V)) a.property⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun x : span K (A : Set V) => x.val) h))

theorem two_levels (d : finrank K V = 3) (o : (2 : K) ≠ 0) (w : width O = 1)
    {A : AddSubgroup V} (a : Nat.card K < Nat.card A) :
    ∃ x ∈ A, x ≠ 0 ∧ ∃ y ∈ A, y ≠ 0 ∧ ¬ Same O x y := by
  by_contra! h
  have orth := (one_level o a w h).1
  let W := span K (A : Set V)
  have j : W ≤ perp O.B W := by
    apply Submodule.span_le.mpr
    intro x m y l
    have v : W ≤ LinearMap.ker (O.B.right x) :=
      Submodule.span_le.mpr (fun z p => LinearMap.mem_ker.mpr (orth x m z p))
    exact LinearMap.mem_ker.mp (v l)
  have e := codimension O.B W
  have b := Submodule.finrank_mono j
  have r := a.trans_le (span_size (K := K) A)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W)] at r
  exact r.not_ge ((Nat.pow_le_pow_right Nat.card_pos
    (by omega : finrank K W ≤ 1)).trans_eq (pow_one _))

end QIso.Supplement.FiveDegree
