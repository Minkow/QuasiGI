import Supplement.Panels.Covered
import Supplement.Paired.Degree

/-!
# Combining the chamber and central-subgroup arguments

The paired directions used for the permutation lower bound need not
coincide with the simple roots used to control the automorphisms.
This implication does not require a generating pair.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

open Primitive Factors Diagonal Fusion
variable [Finite G]

theorem Covered.power (h : Covered G) (b : Power G (Nat.card G^2)) :
    Power G (Nat.card (MulAut G)) := b.mono h.square

theorem Covered.test [Nontrivial G] (h : Covered G) (b : Threshold.Square G) :
    Threshold.Test G := b.of_bound h.square

theorem Covered.estimates [IsSimpleGroup G] (h : Covered G) (na : Nonabelian G)
    {F : Type v} [Field F] [Finite F] [Finite I] (D : Directions I F G)
    (i : D.Independent) (c : D.Fused) {a e s : ℕ} (n : 2*s ≤ Nat.card I)
    (v : Nat.card G ≤ Nat.card F^a) (k : 5 ≤ e) (b : e < 40)
    (r : 2^e ≤ Nat.card F^(s+1)) (t : a*2 ≤ (s+1)*(e+1)) :
    Threshold.Test G ∧
    ∀ (J : Subgroup (MulAut G)) (m : ContainsInner J) (B : Subgroup J),
      ¬ (inside m).range ≤ B → ComponentCost B.index (bits J) := by
  have l := h.power (D.square i n c v k b r t)
  refine ⟨l.test,?_⟩
  intro J m B d
  rw [B.index_eq_card]
  exact l.component na J m _ (coset_faithful m d)

end QIso.Supplement.Panels
