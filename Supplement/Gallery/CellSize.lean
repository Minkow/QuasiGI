import Supplement.Gallery.Cover
import Mathlib.Tactic.Group

/-!
# Counting without disjointness of the cells

A lengthening step uses at most one parameter from its simple
root group. The upper bounds below only use a surjection.
Uniqueness of Bruhat coordinates is unnecessary.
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

omit [Finite G] in
theorem initial : D.cell 1 = D.B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b,m,c,n,rfl⟩
    rw [mul_one]
    exact D.B.mul_mem m n
  intro x m
  simpa using D.on_left m (D.contains 1)

theorem insert (i : Bool) {b : G} (m : b ∈ D.B) :
    ∃ r ∈ C.pos i, ∃ a ∈ D.B, b*C.turn i = r*C.turn i*a := by
  obtain ⟨u,t,r,h,e⟩ := D.isolate i (D.B.inv_mem m)
  have z := D.t_le (D.turn_square i)
  refine ⟨r⁻¹,(C.pos i).inv_mem h,_,D.B.mul_mem
    (D.B.mul_mem (D.B.inv_mem z) (D.B.inv_mem t)) z,?_⟩
  have k : b = (u*C.turn i*r)⁻¹*C.turn i := by rw [←e]; group
  rw [k]
  group

theorem step_size (i : Bool) (w : G) :
    (D.cell (C.turn i*w)).ncard ≤ Nat.card (C.pos i) * (D.cell w).ncard := by
  let f (p : G × G) := p.1 * C.turn i * p.2
  have h : D.cell (C.turn i*w) ⊆ f '' ((C.pos i : Set G) ×ˢ D.cell w) := by
    rintro _ ⟨b,m,c,t,rfl⟩
    obtain ⟨r,l,a,n,e⟩ := D.insert i m
    refine ⟨(r,a*w*c),⟨l,D.absorb (D.contains w) n t⟩,?_⟩
    change r * C.turn i * (a*w*c) = _
    rw [←mul_assoc b,e]
    simp only [mul_assoc]
  apply (Set.ncard_le_ncard h).trans
  apply (Set.ncard_image_le (Set.toFinite _)).trans
  rw [Set.ncard_prod]
  exact le_rfl

theorem even_size (i : Bool) (j : ℕ) :
    (D.cell (C.word i (2*j))).ncard ≤
      (Nat.card K * Nat.card F)^j * Nat.card D.B := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,C.empty,D.initial,pow_zero,one_mul]
    exact le_rfl
  | succ j ih =>
    rw [Nat.mul_succ,C.step,C.step,Bool.not_not]
    apply (D.step_size i _).trans
    apply (Nat.mul_le_mul_left _ (D.step_size (!i) _)).trans
    rw [pow_succ',mul_assoc (Nat.card K * Nat.card F)]
    have b : Nat.card (C.pos i) * Nat.card (C.pos (!i)) = Nat.card K * Nat.card F := by
      cases i <;> simp [C.pos_size,mul_comm]
    rw [←mul_assoc,b]
    exact Nat.mul_le_mul_left _ ih

theorem odd_size (i : Bool) (j : ℕ) :
    (D.cell (C.word i (2*j+1))).ncard ≤
      Nat.card (C.pos i) * ((Nat.card K * Nat.card F)^j * Nat.card D.B) :=
  (D.step_size i _).trans (Nat.mul_le_mul_left _ (D.even_size _ _))

end Gallery

end QIso.Supplement.Hexagon
