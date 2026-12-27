import Supplement.Chamber.Recover

/-!
# Effect of interchanging the two simple roots

Each half gives at most one sign. A commutator fixes all four
root groups setwise. When the two root fields have different
orders neither sign is available.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

def oriented : Subgroup D.both where
  carrier := {a | (∀ i, a.val • C.pos i = C.pos i) ∧ (∀ i, a.val • C.neg i = C.neg i)}
  one_mem' := ⟨fun _ => one_smul (MulAut G) _,fun _ => one_smul (MulAut G) _⟩
  mul_mem' := by
    rintro a b ⟨x,y⟩ ⟨z,t⟩
    exact ⟨fun i => (mul_smul a.val b.val _).trans (by rw [z,x]),
      fun i => (mul_smul a.val b.val _).trans (by rw [t,y])⟩
  inv_mem' := by
    rintro a ⟨x,y⟩
    exact ⟨fun i => inv_smul_eq_iff.mpr (x i).symm, fun i => inv_smul_eq_iff.mpr (y i).symm⟩

def Respects (R : Bool → Subgroup G) :=
  ∀ a : D.both, ∀ i, ∃ j, a.val • R i = R j

omit [Finite G] in
theorem effect {R : Bool → Subgroup G} (r : D.Respects R) (a : D.both) :
    (∀ i, a.val • R i = R i) ∨ ∀ i, a.val • R i = R (!i) := by
  by_cases b : R true = R false
  · left
    intro i
    obtain ⟨j,w⟩ := r a i
    rw [w]
    cases i <;> cases j <;> simp [b]
  obtain ⟨i,x⟩ := r a true
  obtain ⟨j,y⟩ := r a false
  have n : i ≠ j := fun t => b (smul_left_cancel a.val (by rw [x,y,t]))
  have h : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  cases i
  · exact Or.inr (by rintro (_|_); exact y; exact x)
  exact Or.inl (by rintro (_|_); exact y; exact x)

def sign (R : Bool → Subgroup G) (a : D.both) :=
  decide (∀ i, a.val • R i = R i)

omit [Finite G] in
theorem same_sign {R : Bool → Subgroup G} (r : D.Respects R)
    {a b : D.both} (e : D.sign R a = D.sign R b) (i : Bool) :
    (b⁻¹*a : D.both).val • R i = R i := by
  have m : (∀ j, a.val • R j = R j) ↔ ∀ j, b.val • R j = R j := by
    unfold sign at e
    exact ⟨fun h => of_decide_eq_true (e ▸ decide_eq_true h),
      fun h => of_decide_eq_true (e.symm ▸ decide_eq_true h)⟩
  change (b.val⁻¹*a.val) • R i = R i
  rw [mul_smul,inv_smul_eq_iff]
  by_cases x : ∀ j, a.val • R j = R j
  · rw [x,m.mp x]
  rw [(D.effect r a).resolve_left x,(D.effect r b).resolve_left (mt m.mpr x)]

omit [Finite G] in
theorem fixes_commutator {R : Bool → Subgroup G} (r : D.Respects R)
    (a b : D.both) (i : Bool) : (a*b*a⁻¹*b⁻¹ : D.both).val • R i = R i := by
  have h (j : Bool) : (a*b : D.both).val • R j = (b*a : D.both).val • R j := by
    change (a.val*b.val) • R j = (b.val*a.val) • R j
    rcases D.effect r a with x|x <;> rcases D.effect r b with y|y <;>
      simp only [mul_smul,x,y]
  obtain ⟨j,t⟩ := r (b*a)⁻¹ i
  have e : a*b*a⁻¹*b⁻¹ = a*b*(b*a)⁻¹ := by rw [mul_inv_rev,mul_assoc]
  rw [e,Subgroup.coe_mul,mul_smul,t,h,←t,Subgroup.coe_inv,smul_inv_smul]

variable [Finite K] [Finite F] (size : 2 < Nat.card K)
include size

theorem pos_action : D.Respects C.pos := fun a => D.positives_perm size a.property

theorem neg_action : D.Respects C.neg := fun a => D.negatives_perm size a.property

theorem signs_fixed : derivedSeries D.both 1 ≤ D.oriented := by
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  exact ⟨D.fixes_commutator (D.pos_action size) a b,D.fixes_commutator (D.neg_action size) a b⟩

theorem count_signs : Nat.card D.both ≤ 4 * Nat.card D.oriented := by
  let v (a : D.both) := (D.sign C.pos a,D.sign C.neg a)
  have s : Nat.card (Bool × Bool) = 4 := by simp
  rw [←s]
  apply Index.label_count _ id Function.injective_id v
  intro a b t
  exact ⟨D.same_sign (D.pos_action size) (congrArg Prod.fst t),
    D.same_sign (D.neg_action size) (congrArg Prod.snd t)⟩

theorem different (e : Nat.card K ≠ Nat.card F) : D.oriented = ⊤ := by
  apply top_unique
  intro a _
  have q {R : Bool → Subgroup G} (r : D.Respects R)
      (y : Nat.card (R true) ≠ Nat.card (R false)) : ∀ i, a.val • R i = R i := by
    apply (D.effect r a).resolve_right
    intro h
    have v := aut_card a.val (R true)
    rw [h] at v
    exact y v.symm
  exact ⟨q (D.pos_action size) (by simpa [C.pos_size] using e),
    q (D.neg_action size) (by simpa [C.neg_size,C.pos_size] using e)⟩

end Gallery

end QIso.Supplement.Hexagon
