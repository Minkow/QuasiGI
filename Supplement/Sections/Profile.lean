import Supplement.Sections.Estimates

/-!
# Section-based size certificates

The simple group in the section need not be the whole group, and
nothing is required of the kernel of the map onto it.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Sections
open Module Subgroup Overlap
universe u v w
variable {G : Type v} [Group G] {T : Type w} [Group T]

open Realization Polar

/-- A size certificate using one field, one matrix section, or one element.
The weight is one for the group and two for its automorphism group. -/
inductive Profile (G : Type v) [Group G] (a k : ℕ) : Prop where
  | bounded (size : a ≤ 2^(800*k))
  | element (t : G) (size : a ≤ orderOf t ^ (20*k))
  | line {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
      [IsSimpleGroup (LinearQuotient K V)] (d : finrank K V = 2)
      (h : Occurs (LinearQuotient K V) G) (size : a ≤ Nat.card K ^ (19*k))
  | linear {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
      [IsSimpleGroup (LinearQuotient K V)] (d : 2 < finrank K V)
      (h : Occurs (LinearQuotient K V) G) (size : a ≤ Nat.card K ^ ((finrank K V-1)*20*k))
  | polar {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
      {O : Model K V} [IsSimpleGroup (Projectivization (fullGroup O))]
      (d : 9 ≤ finrank K V) (h : Occurs (Projectivization (fullGroup O)) G)
      (size : a ≤ Nat.card K ^ (((finrank K V-3)*20-2)*k))

variable [Finite G] [IsSimpleGroup G]

theorem Profile.height {a k : ℕ} (h : Profile G a k) :
    ∃ t : G, a ≤ Threshold.height t ^ (20*k) := by
  have read {q e : ℕ} (b : Fits G q e) (s : a ≤ q^(e*k)) :
      ∃ t : G, a ≤ Threshold.height t ^ (20*k) := by
    refine ⟨1,s.trans ?_⟩
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left b _
  cases h with
  | bounded s =>
    apply read (q := 2) (e := 800) _ s
    unfold Fits
    exact le_trans (by rw [←pow_mul] : 2^800 ≤ (2^40)^20)
      (Nat.pow_le_pow_left (base G) _)
  | element t s =>
    exact ⟨t,s.trans (Nat.pow_le_pow_left (le_trans (le_max_right _ _) (le_max_right _ _)) _)⟩
  | line d l s => exact read (l.line d) s
  | linear d l s => exact read (l.linear d) s
  | polar d l s => exact read (l.polar d) s

theorem Profile.square (h : Profile G (Nat.card G) 1) : Threshold.Square G := h.height

theorem Profile.test (h : Profile G (Nat.card (MulAut G)) 2) : Threshold.Test G := h.height

end QIso.Supplement.Sections
