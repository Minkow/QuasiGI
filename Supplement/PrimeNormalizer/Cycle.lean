import Supplement.PrimeNormalizer.Transfer
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# A normalizer bound from the permutation cycle type

The centralizer embeds in that of a single generator. The
normalizer quotient embeds in the automorphism group of the
cyclic group. Both estimates are divisibilities.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime]
variable {X : Type u}
variable [Finite G]

theorem normalizer_bound {H : Subgroup G} (s : Nat.card H = p)
    (φ : G →* Perm X) (i : Function.Injective φ)
    {x : G} (m : x ∈ H) : Nat.card H.normalizer ∣
      (p-1) * Nat.card (centralizer ({φ x} : Set (Perm X))) := by
  have c : IsCyclic H := isCyclic_of_prime_card s
  have r := H.normalizerMonoidHom.range.card_subgroup_dvd_card
  rw [c.card_mulAut,s,Nat.totient_prime (Fact.out : p.Prime)] at r
  rw [←H.normalizerMonoidHom.ker.index_mul_card,Subgroup.index_ker]
  refine mul_dvd_mul r ?_
  let f := (φ.comp H.normalizer.subtype).comp H.normalizerMonoidHom.ker.subtype
  have b : f.range ≤ centralizer ({φ x} : Set (Perm X)) := by
    rintro _ ⟨a,rfl⟩
    have h := (Subgroup.normalizerMonoidHom_ker H).le a.property
    rw [mem_subgroupOf] at h
    rw [mem_centralizer_iff]
    rintro _ (e : _ = φ x)
    rw [e]
    exact (show Commute x a.val.val from mem_centralizer_iff.mp h x m).map φ |>.eq
  have j : Function.Injective f :=
    i.comp (H.normalizer.subtype_injective.comp H.normalizerMonoidHom.ker.subtype_injective)
  exact dvd_trans (dvd_of_eq (Nat.card_congr (f.ofInjective j).toEquiv)) (card_dvd_of_le b)

theorem prime_type [Fintype X] [DecidableEq X] {g : Perm X} (a : orderOf g = p) :
    ∃ k : ℕ, 0 < k ∧ g.cycleType = Multiset.replicate k p ∧
      Nat.card (Function.fixedPoints g) + k*p = Nat.card X ∧
      Nat.card (centralizer ({g} : Set (Perm X))) =
        (Nat.card (Function.fixedPoints g)).factorial * p^k * k.factorial := by
  obtain ⟨n,t⟩ := Perm.cycleType_prime_order (σ := g)
    (a.symm ▸ (Fact.out : p.Prime))
  rw [a] at t
  refine ⟨n+1,Nat.succ_pos _,t,?_,?_⟩
  · have d := g.support.card_le_univ
    rw [←g.sum_cycleType] at d
    have u : g.cycleType.sum = (n+1)*p := by rw [t,Multiset.sum_replicate,smul_eq_mul]
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,g.card_fixedPoints,←u,Nat.sub_add_cancel d]
  rw [g.nat_card_centralizer,Nat.card_eq_fintype_card,g.card_fixedPoints,t]
  rw [Multiset.prod_replicate,Multiset.toFinset_replicate,if_neg (Nat.succ_ne_zero _),
    Finset.prod_singleton,Multiset.count_replicate_self]

end QIso.Supplement.Witt
