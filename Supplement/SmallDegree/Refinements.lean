import Supplement.PolarPair.Admissible
import Supplement.FullDegree.Binary
import Supplement.Index.MatrixOrder

/-!
# Quadratic refinements of a binary alternating form

The transvection at a singular vector changes the quadratic
refinement by the corresponding linear functional. Distinct
vectors give disjoint translates of the marked group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable [Finite V] {x : V}

theorem change (q : Nat.card K = 2) (m : O.marked = true) (s : Singular O x) :
    ∃ g ∈ O.B.iso, ∀ y, O.q (g y) = O.q y + O.B x y := by
  have e : O.s.σ 1 = 1 * O.s.η := by
    have n : O.s.η ≠ 0 := by
      intro h
      have t := O.s.norm
      rw [h,zero_mul] at t
      exact zero_ne_one t
    rw [map_one,one_mul,binary_one q n]
  obtain ⟨g,h,a⟩ := Long.form e s
  refine ⟨g,h,fun y => ?_⟩
  rw [a,one_mul,(O.extra m).2.2,(O.extra m).2.1,s.2,mul_zero,add_zero,O.B.scale]
  by_cases b : O.B x y = 0
  · rw [b,zero_mul]
  rw [binary_one q (show O.B y x ≠ 0 from fun r => b (O.B.flip_zero r)),mul_one]

theorem refinements (q : Nat.card K = 2) (m : O.marked = true) :
    Nat.card (Shell O 0) * Nat.card (fullGroup O) ≤ Nat.card O.B.iso := by
  letI := Implementer.finiteLinear K V
  have s (v : Shell O 0) : Singular O v.val :=
    ⟨binary_self O q _,v.property.2.trans (q_origin O)⟩
  choose t h a using fun v => change q m (s v)
  let f (p : Shell O 0 × fullGroup O) : O.B.iso :=
    ⟨p.2.val * t p.1, O.B.iso.mul_mem p.2.property.1 (h p.1)⟩
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨v,g⟩ ⟨w,j⟩ e
  have l : g.val * t v = j.val * t w := congrArg Subtype.val e
  have b : v = w := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply O.B.reg
    intro y
    have p := congrArg (fun u : V ≃ₗ[K] V => O.q (u y)) l
    change O.q (g.val (t v y)) = O.q (j.val (t w y)) at p
    rw [g.property.2,j.property.2,a,a] at p
    rw [O.B.sub_left,sub_eq_zero]
    exact add_left_cancel p
  subst w
  exact Prod.ext rfl (Subtype.ext (mul_right_cancel l))

variable [Finite K]

theorem eight_form (O : Model K V) (d : finrank K V = 8) (q : Nat.card K = 2) :
    Nat.card O.B.iso ≤ 2^36 := by
  have h := form_order O.B
  rw [d,q] at h
  exact le_of_not_gt fun e => (Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)).not_ge
    (by rw [←pow_mul]; exact h)

theorem eight_marked (d : finrank K V = 8) (q : Nat.card K = 2) (m : O.marked = true) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 2^31 := by
  have a := from_seven O (by omega)
  rw [Nat.card_units,q,show 2-1 = 1 from rfl,one_mul] at a
  have b := lower O (by omega) (0:V)
  rw [q,d] at b
  have u := (Nat.mul_le_mul_right _ (show 120 ≤ Nat.card (Shell O 0) by omega)).trans
    ((refinements q m).trans (eight_form O d q))
  omega

theorem eight (O : Model K V) (d : finrank K V = 8) (q : Nat.card K = 2) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ≤ 3*2^36 := by
  letI := Implementer.finiteLinear K V
  have a := from_seven O (by omega)
  rw [Nat.card_units,q,show 2-1 = 1 from rfl,one_mul] at a
  exact a.trans (Nat.mul_le_mul_left _ ((Subgroup.card_le_of_le
    (show fullGroup O ≤ O.B.iso from inf_le_left)).trans (eight_form O d q)))

end QIso.Supplement.SmallDegree
