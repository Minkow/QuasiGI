import Supplement.PairedForms.Costs
import Supplement.CentralCoordinates.Free

/-!
# Four ordinary pairs and three auxiliary pairs

An invertible scalar, an involutory trace form and the degenerate
binary form lead to different degree arguments. The first two
combine commutator pairs. In characteristic two the additional
abelian coordinates can instead be counted by their conjugates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PairedForms
open Multiplicative Fusion
universe v u w t
variable {G F : Type v} [Group G] [Field F] {I : Type u} {J : Type w}
  {L : Multiplicative F →* G}

open CentralCoordinates
namespace Pairs
variable [Finite I] [Finite F] [Finite G] [Finite J]

theorem scalar (D : Pairs I L) (E : Blocks J F L) (b : D.toBlocks.Apart E)
    (r : Transitive L) (l : 7 ≤ Nat.card I + Nat.card J) (q : 3 ≤ Nat.card F)
    {a : F} (u : a ≠ 0) (h : ∀ i t s, ⁅E.x i t,E.y i s⁆ = L (ofAdd (a*t*s)))
    {n : ℕ} (p : n ≤ Nat.card F ^ 88) : Power G n := by
  apply (D.join _ (b.scalar u h)).seven r _ q p
  rwa [Nat.card_sum]

theorem trace {K : Type v} [Field K] (T : Involution F K)
    (D : Pairs I L) (E : Blocks J K L) (b : D.toBlocks.Apart E) (r : Transitive L)
    (l : 10 ≤ Nat.card I + Nat.card J * 2) (h : E.TraceLaw T)
    {n : ℕ} (p : n ≤ Nat.card F ^ 132) : Power G n := by
  apply (D.join _ (b.doubled h)).ten r _ p
  rwa [Nat.card_sum,Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]

theorem quadratic {K : Type v} [Field K] [Algebra F K] [Finite K]
    (d : Module.finrank F K = 2)
    (D : Pairs I L) (E : Blocks J K L) (b : D.toBlocks.Apart E) (r : Transitive L)
    (l : 10 ≤ Nat.card I + Nat.card J * 2)
    (h : ∀ i x y a, x*y^Nat.card F + x^Nat.card F*y = algebraMap F K a →
      ⁅E.x i x,E.y i y⁆ = L (ofAdd a))
    {n : ℕ} (p : n ≤ Nat.card F ^ 132) : Power G n := by
  apply D.trace (Involution.quadratic d) E b r l _ p
  intro i x y a e
  apply h
  rwa [Involution.formula] at e

end Pairs

namespace Binary
variable {D : CentralCoordinates.Array J F G}

theorem scaling (m : D.Moves) (n : D.z (ofAdd 1) ≠ 1) : Transitive D.z := by
  refine ⟨n,?_⟩
  intro a h
  obtain ⟨g,_,f⟩ := m.scale (Units.mk0 a h)
  have l := f 1
  rw [MulAut.conj_apply,Units.val_mk0,mul_one,mul_inv_eq_iff_eq_mul] at l
  exact ⟨g,l⟩

variable [CharP F 2] [Finite I] [Finite F] [Finite G]

theorem model (P : Pairs I D.z) (m : D.Moves) (b : D.Abelian)
    (n : D.z (ofAdd 1) ≠ 1) (l : 4 ≤ Nat.card I) (s : 3 ≤ Nat.card J)
    (u : ∀ i t, ∀ z ∈ D.entries, Commute (P.x i t) z)
    (v : ∀ i t, ∀ z ∈ D.entries, Commute (P.y i t) z) :
    Amplification.Model G (Nat.card F ^ 9) := by
  let j := (scaling m n).injective
  apply m.certificate b (P.directions j) (P.independent j) _ s rfl
  · rintro (i|i)
    · exact u i
    exact v i
  rw [Nat.card_sum]
  omega

end Binary

end QIso.Supplement.PairedForms
