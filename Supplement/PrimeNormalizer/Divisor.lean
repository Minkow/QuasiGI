import Supplement.PrimeNormalizer.Cycle
import Supplement.PrimeNormalizer.Fixed

/-!
# Prime cycles and the cardinality of a Sylow normalizer

The argument uses the actual faithful permutation action.
Fixed points of the subgroup agree with those of its generator.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime]
variable {X : Type u} [MulAction G X]
variable [Finite G]

theorem prime_generator {H : Subgroup G} (s : Nat.card H = p) :
    ∃ g : G, orderOf g = p ∧ zpowers g = H := by
  obtain ⟨g,e⟩ := exists_prime_orderOf_dvd_card' (G := H) p (dvd_of_eq s.symm)
  have d : orderOf g.val = p := (Subgroup.orderOf_coe g).trans e
  exact ⟨g.val,d,Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr g.property)
    (by rw [Nat.card_zpowers,d,s])⟩

omit [Finite G] in
theorem fixed_generator {g : G} :
    Fix (zpowers g) X = Function.fixedPoints (toPermHom G X g) := by
  ext x
  rw [fixed_iff,zpowers_le,mem_stabilizer_iff]
  rfl

omit [Finite G] in
theorem faithful_action (G : Type v) (X : Type u) [Group G] [MulAction G X]
    [FaithfulSMul G X] : Function.Injective (toPermHom G X) := by
  intro g h e
  exact eq_of_smul_eq_smul fun x : X => congrArg (fun f : Perm X => f x) e

theorem divisor (X : Type u) [MulAction G X] [FaithfulSMul G X] [Finite X]
    {H : Subgroup G} (s : Nat.card H = p) :
    ∃ k : ℕ, 0 < k ∧ Nat.card (Fix H X) + k*p = Nat.card X ∧
      Nat.card H.normalizer ∣ (p-1) *
        ((Nat.card (Fix H X)).factorial * p^k * k.factorial) := by
  letI := Fintype.ofFinite X
  obtain ⟨g,d,rfl⟩ := prime_generator s
  have h := faithful_action G X
  obtain ⟨k,b,_,t,v⟩ := prime_type ((orderOf_injective _ h g).trans d)
  have r := normalizer_bound s _ h (mem_zpowers g)
  rw [v] at r
  rw [fixed_generator]
  exact ⟨k,b,t,r⟩

end QIso.Supplement.Witt
