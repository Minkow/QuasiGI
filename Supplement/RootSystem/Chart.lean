import Supplement.Panels.Positions
import Supplement.Amalgam.Transport

/-!
# Paired roots without a common parameter field

Index opposite pairs by their positive members. Each elementary
reflection exchanges the two members at one index and permutes
the other pairs without changing their signs. A descent in height
reaches a simple pair. No presentation of a Weyl group is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

structure Chart (P : Frame I K G) (R : Type w) where
  A : R → Subgroup G
  Z : R → Subgroup G
  base : I → R
  step : I → Equiv.Perm R
  ht : R → ℕ
  plus : ∀ i, A (base i) = P.pos i
  minus : ∀ i, Z (base i) = P.neg i
  pivot : ∀ i, step i (base i) = base i
  upper : ∀ i r, r ≠ base i → move (P.axis i).s (A r) = A (step i r)
  lower : ∀ i r, r ≠ base i → move (P.axis i).s (Z r) = Z (step i r)
  least : ∀ i r, ht (base i) ≤ ht r
  descend : ∀ r, (∃ i, r = base i) ∨ ∃ i, r ≠ base i ∧ ht (step i r) < ht r
  scales : ∀ i (a : (K i)ˣ) j, ∃ b : (K j)ˣ, Weight (P.axis j) ((P.axis i).scale a) b
  collect : ∀ r t, ⁅A r,A t⁆ ≤ ⨆ x, ⨆ (_ : ht r < ht x ∧ ht t < ht x), A x

namespace Chart
variable (D : Chart P R)

theorem base_injective : Function.Injective D.base := by
  intro i j h
  exact P.pos_injective (by rw [←D.plus,←D.plus,h])

theorem off {i : I} {x : R} (a : x ≠ D.base i) : D.step i x ≠ D.base i :=
  fun e => a ((D.step i).injective (e.trans (D.pivot i).symm))

theorem across {i : I} {x : R} (a : x ≠ D.base i) :
    ∃ y, y ≠ D.base i ∧ move (P.axis i).s (D.A y) = D.A x ∧
      move (P.axis i).s (D.Z y) = D.Z x := by
  obtain ⟨y,rfl⟩ := (D.step i).surjective x
  have n : y ≠ D.base i := fun e => a (by rw [e,D.pivot])
  exact ⟨y,n,D.upper i y n,D.lower i y n⟩

theorem reduce {m : R → Prop} (a : ∀ i, m (D.base i))
    (s : ∀ x i, x ≠ D.base i → m (D.step i x) → m x) (x : R) : m x := by
  rcases D.descend x with ⟨i,rfl⟩|⟨i,n,h⟩
  · exact a i
  exact s x i n (reduce a s (D.step i x))
termination_by D.ht x

end Chart

end QIso.Supplement.RootSystem
