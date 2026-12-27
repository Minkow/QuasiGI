import Supplement.Panels.Solvable

/-!
# Counting the label-preserving automorphisms

The scalar and prime-field automorphism on each positive direction
determine an automorphism in the kernel. The estimate allows unrelated
field labels and at most 24 diagram permutations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Panels
open Subgroup Equiv Hexagon
universe u v
variable {I : Type u} {K : I → Type v} [∀ i, Field (K i)] {G : Type v} [Group G]

namespace Frame.Permutes
variable {P : Frame I K G} {A : Subgroup (MulAut G)} (w : P.Permutes A)
  [∀ i, Finite (K i)]

variable [Fintype I] (p : ℕ) [Fact p.Prime] [∀ i, Algebra (ZMod p) (K i)]

theorem kernel_bound : Nat.card w.action.ker ≤
    ∏ i : I, ((Nat.card (K i) - 1) * Module.finrank (ZMod p) (K i)) := by
  choose u σ e using fun (a : w.action.ker) (i : I) =>
    (P.axis i).opposed p (w.pos_fixed a.property i) (w.neg_fixed a.property i)
  let f (a : w.action.ker) (i : I) := (u a i,σ a i)
  have j : Function.Injective f := by
    intro a b k
    refine Subtype.ext (Subtype.ext (P.determined (w.neg_fixed a.property)
      (w.neg_fixed b.property) ?_))
    intro i x
    have y : u a i = u b i := congrArg Prod.fst (congrFun k i)
    have z : σ a i = σ b i := congrArg Prod.snd (congrFun k i)
    rw [e,e,y,z]
  have b := Nat.card_le_card_of_injective f j
  rw [Nat.card_pi] at b
  apply b.trans_eq
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_prod,Nat.card_units,IsGalois.card_aut_eq_finrank]

include w in
theorem count [Finite G] (d : Diagram.Small P.adjacent) : Nat.card A ≤
    24 * ∏ i : I, ((Nat.card (K i) - 1) * Module.finrank (ZMod p) (K i)) := by
  rw [←w.action.ker.index_mul_card]
  exact Nat.mul_le_mul (d.index w.preserves) (w.kernel_bound p)

end Frame.Permutes

end QIso.Supplement.Panels
