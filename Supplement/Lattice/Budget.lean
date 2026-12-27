import Supplement.Lattice.Rank

/-!
# Comparing the root count to the number of paired directions

Let N count the positive roots and m the roots pairing to one
with a chosen simple root. The comparison absorbs an order bound
with exponent 3N+3r for the full automorphism group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimplyLaced
open Finset
universe u v
variable {I : Type u}

theorem root_budget {r m N : ℕ} (lo : 6 ≤ r) (hi : r ≤ 8) (t : 4*r ≤ m+4)
    (b : 4*N ≤ r*(m+4)) : ∃ s e : ℕ,
    2*s ≤ m ∧ 5 ≤ e ∧ e < 40 ∧ e ≤ s+1 ∧ 3*N+3*r ≤ (s+1)*(e+1) := by
  let s := m/2
  let j := s+1
  have u : 2*r ≤ j+1 := by dsimp [j,s]; omega
  have v : 11 ≤ j := by omega
  have x : m+4 ≤ 2*j+3 := by dsimp [j,s]; omega
  have h : 4*(3*N+3*r) ≤ 3*r*(2*j+7) := by
    have a := b.trans (Nat.mul_le_mul_left r x)
    linarith only [a]
  by_cases d : j < 40
  · refine ⟨s,j,by dsimp [s]; omega,by omega,d,le_rfl,?_⟩
    have k := Nat.mul_le_mul_right (2*j+7) u
    have g := Nat.mul_le_mul_right (j+1) (show 3*(2*j+7) ≤ 8*j by omega)
    change 3*N+3*r ≤ j*(j+1)
    linarith only [g,h,k]
  refine ⟨s,39,by dsimp [s]; omega,by decide,by decide,show 39 ≤ j by omega,?_⟩
  have a := Nat.mul_le_mul_right (2*j+7) hi
  change 3*N+3*r ≤ j*(39+1)
  linarith only [h,a,v]

namespace Shape
variable [Fintype I] {P : Form I} (F : Shape P)

include F in
theorem budget (o : P.Obtuse) : ∃ (i : I) (s e : ℕ),
    2*s ≤ (P.near (simple i)).card ∧ 5 ≤ e ∧ e < 40 ∧ e ≤ s+1 ∧
      3*P.positiveRoots.card + 3*Nat.card I ≤ (s+1)*(e+1) := by
  obtain ⟨i,_,t,b⟩ := P.select o (F.branch o)
  exact ⟨i,root_budget (F.range o).1 (F.range o).2 t b⟩
end Shape

end QIso.Supplement.SimplyLaced
