import Supplement.PrimeNormalizer.Divisor

/-!
# Prime Sylow subgroups in nested groups

For a prime occurring exactly once in the larger order, a
Sylow subgroup in the smaller group has full size as soon as
that prime divides its order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {p q : ℕ} [Fact p.Prime]
variable [Finite G]

omit [Fact p.Prime] in
theorem occurs_once {n k : ℕ} (n1 : 0 < n) (e : p^n ∣ k)
    (d : ¬p^2 ∣ k) : n = 1 := by
  by_contra h
  exact d (dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ n)) e)

theorem once (P : Sylow p G) (h : p ∣ Nat.card G) (d : ¬ p^2 ∣ Nat.card G) :
    Nat.card P = p := by
  obtain ⟨n,e⟩ := P.isPGroup'.exists_card_eq
  have a := P.dvd_card_of_dvd_card h
  have b := (P : Subgroup G).card_subgroup_dvd_card
  rw [e] at a b ⊢
  have q : 0 < n := by
    by_contra! k
    rw [show n=0 by omega,pow_zero] at a
    exact (Fact.out : p.Prime).not_dvd_one a
  rw [occurs_once q b d,pow_one]

omit [Finite G] in
theorem as_sylow {H : Subgroup G}
    (a : Nat.card H = p) (b : ¬ p^2 ∣ Nat.card G) :
    ∃ P : Sylow p G, P.toSubgroup = H := by
  have n : ¬ p ∣ H.index := by
    intro h
    apply b
    rw [←H.index_mul_card,a,sq]
    exact mul_dvd_mul h dvd_rfl
  exact ⟨(IsPGroup.of_card (p := p) (n := 1)
    (by rw [pow_one]; exact a : Nat.card H = _)).toSylow n,rfl⟩

omit [Finite G] in
theorem in_larger {K : Subgroup G} (P : Sylow p K) (s : Nat.card P = p)
    (d : ¬ p^2 ∣ Nat.card G) :
    ∃ Q : Sylow p G, Q.toSubgroup = P.toSubgroup.map K.subtype := by
  have c : Nat.card (P.toSubgroup.map K.subtype) = p :=
    (Subgroup.card_map_of_injective K.subtype_injective).trans s
  exact as_sylow c d

theorem normalizer_mono {K : Subgroup G} (H : Subgroup K) :
    Nat.card H.normalizer ∣ Nat.card (H.map K.subtype).normalizer := by
  have a : H.normalizer.map K.subtype ≤ (H.map K.subtype).normalizer := by
    rintro _ ⟨g,h,rfl⟩
    apply mem_normalizer_fintype
    rintro _ ⟨y,m,rfl⟩
    exact ⟨_,(mem_normalizer_iff.mp h y).mp m,rfl⟩
  have k := card_dvd_of_le a
  rwa [Subgroup.card_map_of_injective K.subtype_injective] at k

end QIso.Supplement.Witt
