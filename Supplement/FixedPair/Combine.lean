import Supplement.FixedPair.Extract
import Supplement.PolarPair.Support

/-!
# Two transformations while reserving one pair

Multiply a square diagonal by the conjugated unipotent
translation. A field-cardinality power removes the translation
and keeps the diagonal. The mixed shear can then be separated
from the signed cycle in the other generator.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}

theorem large [Finite K] (r : Enough s) : 3 < Nat.card K := by
  have n := Nat.card_le_card_of_injective (Subtype.val : fixedUnits s → Kˣ) Subtype.val_injective
  rw [Nat.card_units] at n
  unfold Enough at r
  omega

theorem isolate [Fintype K] (P : Pair O) {x : Kˣ}
    (p : Commute (axis P x) g) (a : g ^ (Fintype.card K ^ 2) = 1)
    (b : axis P x * g ∈ H) : axis P x ∈ H ∧ g ∈ H := by
  have h := H.pow_mem b (Fintype.card K ^ 2)
  have k : x ^ (Fintype.card K ^ 2) = x := Units.ext (by
    rw [Units.val_pow_eq_pow_val,FiniteField.pow_card_pow])
  rw [p.mul_pow,a,mul_one,←map_pow,k] at h
  exact ⟨h,(H.mul_mem_cancel_left h).mp b⟩

theorem combine [Fintype K] (r : Enough O.s) (beginning : Starter O.s i)
    (p : g ∈ Recognition.Derived O) (u : g (E C i) = E C i)
    (v : g (F C i) = F C i) (pow : g ^ (Fintype.card K ^ 2) = 1) :
    ∃ y z : Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V),
      y.val ∈ H → z.val ∈ H → ContainsLinear C H ∧ g ∈ H := by
  obtain ⟨σ,A,f,e,a,b,c⟩ := beginning
  let P := planePair C i
  obtain ⟨t,k⟩ := IsCyclic.exists_monoid_generator (α := fixedUnits O.s)
  have j := LowPolar.derived P t.val (unit_fixed t)
  have l := LowPolar.image C (large r)
  let G := Recognition.Derived O
  refine ⟨⟨_,G.mul_mem j p⟩,⟨_,G.mul_mem (l (BlockTest.move K e a)) (l A)⟩,?_⟩
  intro H m q
  obtain ⟨d,w⟩ := isolate P (same_line (Recognition.inside O p) u v _) pow m
  have y := ray (e := e) (C := C) (a := a) b r (RankOne.axes_of_generator P k d) q
  have h : linear C A ∈ H := (H.mul_mem_cancel_left
    (show X C e a ∈ H from y.start)).mp q
  exact ⟨start H C (c _ h y),w⟩

end QIso.Supplement.FixedPair
