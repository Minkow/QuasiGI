import Supplement.SimpleOrders.Price

/-!
# The primitive permutation price from simple group orders
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SimpleOrders
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

open MulAction Soluble

/-- A primitive action above the exceptional degrees costs at most
four times the degree minus four. The nonalternating clause does
not require an order estimate of the form m^(1+log m). -/
theorem large (cost : Local.{u}) (G X : Type u) [Group G] [Finite G] [Finite X]
    [Nontrivial G] [Nontrivial X] [MulAction G X] (prim : IsPreprimitive G X)
    (k : Function.Injective (toPermHom G X)) (high : 25 ≤ Nat.card X) :
    permWeight.total G ≤ 4*((Nat.card X:ℝ)-1) := by
  obtain ⟨M,_,atom⟩ := Socle.atom_inside (G := G) (A := ⊤) inferInstance top_ne_bot
  letI := atom.normal
  haveI := Primitive.transitive k prim atom.nonzero
  by_cases reg : Nat.card M ≤ Nat.card X
  · exact (perm_bits G).trans (original high (regular k reg))
  have big := lt_of_not_ge reg
  have faithful := faithful_conjugation k prim big
  obtain ⟨T,_,_,q,h,b⟩ := simple_factor atom (nonabelian k big)
  letI : Finite T := Finite.of_surjective _ h
  let x := Classical.arbitrary X
  obtain ⟨D⟩ := rows x atom h b
  by_cases u : viewed q x = ⊤
  · exact (perm_bits G).trans (original high (D.diagonal_cost faithful high k u))
  by_cases alt : ∃ l, Factors.Alternating T l
  · obtain ⟨l,t⟩ := alt
    rcases D.alternating faithful high u t with prod|poly
    · have d := Subgroup.card_dvd_of_injective _ k
      rw [Nat.card_perm] at d
      exact Maroti.product (Classical.choice prod) high d
    exact (perm_bits G).trans (original high poly)
  exact (perm_bits G).trans (nonalternating D cost prim faithful high big u
    (fun i z => alt ⟨i,z⟩))

theorem Local.price (a : Local.{u}) : PrimitivePrice.{u} := by
  intro α _ J _ prim
  haveI : Nontrivial α := by
    by_contra! s
    exact (not_subsingleton J) inferInstance
  rw [←Nat.card_eq_fintype_card]
  by_cases small : Nat.card α ≤ 24
  · have d := Subgroup.card_dvd_of_injective J.subtype J.subtype_injective
    rw [Nat.card_perm] at d
    exact Maroti.tiny small Nat.card_pos (Nat.le_of_dvd (Nat.factorial_pos _) d)
  exact large a _ _ prim J.subtype_injective (by omega)

end QIso.Supplement.SimpleOrders
