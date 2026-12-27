import Supplement.RootSystem.Cover
import Supplement.RootSystem.Torus
import Supplement.Gallery.Intersection

/-!
# Recognizing the positive subgroup by its normalizer

An extra factor of the characteristic in the index would
also occur in the quotient of the normalizer by the positive
subgroup. Its complementary factor has coprime order.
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
variable (D : Chart P R) [Fintype R] [∀ i, Finite (K i)] [Finite G] [IsSimpleGroup G]

section Count
variable (i : I) (p : ℕ) [∀ i, CharP (K i) p]
include i p

theorem borel_card : Nat.card D.B = Nat.card D.U * Nat.card (torus P) := by
  apply Gallery.product_card le_sup_left le_sup_right _ (fun _ => D.parts)
  letI : Fact p.Prime := ⟨CharP.char_is_prime (K i) p⟩
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp (D.primary p)
  intro x m t
  have a : orderOf x ∣ Nat.card D.U :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,m⟩ : D.U))))
  have b : orderOf x ∣ Nat.card (torus P) :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,t⟩ : (torus P)))))
  rw [e] at a
  exact orderOf_eq_one_iff.mp ((((coprime P i p).pow_left n).of_dvd_left a).eq_one_of_dvd b)

theorem prime_index : ¬p ∣ D.U.index := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime (K i) p⟩
  obtain ⟨n,m⟩ := IsPGroup.iff_card.mp (D.primary p)
  intro h
  have b : p^(n+1) ∣ Nat.card G := by
    rw [←D.U.index_mul_card,m,pow_succ']
    exact mul_dvd_mul h dvd_rfl
  have j := Sylow.prime_pow_dvd_card_normalizer b m
  rw [D.normalizer p,D.borel_card i p,m,pow_succ,
    Nat.mul_dvd_mul_iff_left (pow_pos (CharP.char_is_prime (K i) p).pos n)] at j
  exact (CharP.char_is_prime (K i) p).coprime_iff_not_dvd.mp (coprime P i p) j

end Count

def sylow (i : I) (p : ℕ) [∀ i, CharP (K i) p] [Fact p.Prime] : Sylow p G :=
  (D.primary p).toSylow (D.prime_index i p)

end Chart

end QIso.Supplement.RootSystem
