import Supplement.PlaneAction.Sylow

/-!
# Forcing a normalizer with prime complement

The two primes may be interchanged. A normalizer cannot shrink to
the prime subgroup when the other normalizer misses that prime.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] [Finite G] {K : Subgroup G}
  {p q r : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem inherited (P : Sylow p K) (b : p ∣ Nat.card K)
    (c : ¬p^2 ∣ Nat.card G) {m : ℕ}
    (v : ∀ T : Sylow p G, Nat.card T.toSubgroup.normalizer = m) :
    Nat.card P = p ∧ Nat.card P.toSubgroup.normalizer ∣ m := by
  have h := once P b (fun e => c (e.trans K.card_subgroup_dvd_card))
  obtain ⟨T,e⟩ := in_larger P h c
  have a := normalizer_mono P.toSubgroup
  rw [←e,v] at a
  exact ⟨h,a⟩

theorem unchanged (P : Sylow p G) (Q : Sylow q G)
    (a : Nat.card P = p) (k : ¬p ∣ Nat.card Q.toSubgroup.normalizer)
    (d : Nat.card P.toSubgroup.normalizer ∣ p*r) (u : r.Prime) :
    Nat.card P.toSubgroup.normalizer = p*r := by
  have m := card_dvd_of_le P.toSubgroup.le_normalizer
  rw [a] at m
  refine (full_or_small (Fact.out : p.Prime).pos u m d).resolve_right
    (fun h => noncentral P Q a k ?_)
  have e := Subgroup.eq_of_le_of_card_ge P.toSubgroup.le_normalizer (by rw [a,h])
  letI := isCyclic_of_prime_card a
  letI := IsCyclic.commGroup (α := P.toSubgroup)
  exact e.ge.trans P.toSubgroup.le_centralizer

theorem matched_normalizer (K : Subgroup G) (P : Sylow p G) (Q : Sylow p K)
    {n : ℕ} (a : Nat.card P.toSubgroup.normalizer = n)
    (b : Nat.card Q.toSubgroup.normalizer = n) :
    n ∣ Nat.card K ∧ K.index ≡ 1 [MOD p] :=
  ⟨(dvd_of_eq b.symm).trans Q.toSubgroup.normalizer.card_subgroup_dvd_card,
    index_ratio K P Q (by rw [a,b,one_mul])⟩

end QIso.Supplement.Witt
