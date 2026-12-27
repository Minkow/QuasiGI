import Supplement.RootSystem.Signs
import Supplement.RootSystem.Cover

/-!
# Bounding positions by the same product as the positive group

Encode the image subgroup by one bit per positive index.
Since each parameter field has at least two elements, the
same product of root orders bounds both counts.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.RootSystem
open Hexagon Subgroup SimplyLaced Panels
universe u v w
variable {I : Type u} {R : Type w} {K : I → Type v} [∀ i, Field (K i)]
  {G : Type v} [Group G] {P : Frame I K G}

namespace Chart
variable (D : Chart P R) [Fintype R]

def positions : Set (Subgroup G) := Set.range (fun l => move (word P l) D.U)

theorem bound : Nat.card D.positions ≤ 2 ^ Nat.card R := by
  have h (x : D.positions) : ∃ b : R → Bool, x.val = D.region b := by
    obtain ⟨l,e⟩ := x.property
    exact e ▸ D.encode l
  choose b hb using h
  have m : Function.Injective b := by
    intro x y e
    apply Subtype.ext
    rw [hb x,hb y,e]
  have a := Nat.card_le_card_of_injective b m
  rwa [Nat.card_fun,show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card,Fintype.card_bool]] at a

theorem cost [∀ i, Finite (K i)] :
    Nat.card D.positions ≤ ∏ x, Nat.card (D.A x) := by
  apply D.bound.trans
  rw [Nat.card_eq_fintype_card,←Finset.card_univ,←Finset.prod_const]
  refine Finset.prod_le_prod' ?_
  intro x _
  obtain ⟨i,h⟩ := D.size x
  rw [h]
  exact Finite.one_lt_card

variable [Finite G]

theorem representative (g : G) : ∃ u ∈ D.U, move (u*g) D.U ∈ D.positions := by
  obtain ⟨u,m,l,c,k,rfl⟩ := D.cover g
  refine ⟨u⁻¹,D.U.inv_mem m,l,?_⟩
  rw [mul_assoc u,inv_mul_cancel_left,move_mul,move_iff.mpr (D.normalizes k)]

end Chart

end QIso.Supplement.RootSystem
