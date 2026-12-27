import Supplement.Bruhat.Normalizer
import Supplement.Bruhat.Torus

/-!
# Maximality of the positive p-subgroup

The diagonal part has order prime to p. A larger p-subgroup would
therefore force a larger p-part in the normalizer than its exact
factorization allows.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups Pointwise
namespace QIso.Supplement.SimplyLaced
open Hexagon Subgroup
universe u v
variable {I : Type u} {K G : Type v} [Field K] [Group G] {P : Form I}

namespace LocalData
variable (D : LocalData P K G)

variable [Fintype I] [Finite K] [Finite G] [IsSimpleGroup G]
variable {D} (C : D.roots.Cartan) (S : Shape P)
include C S

theorem borel_card : Nat.card D.B = Nat.card D.U * Nat.card D.torus := by
  apply Gallery.product_card le_sup_left le_sup_right _ (fun _ => D.factor)
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp (D.primary p)
  intro x m t
  have a : orderOf x ∣ Nat.card D.U :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,m⟩ : D.U))))
  have b : orderOf x ∣ Nat.card D.torus :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,t⟩ : D.torus))))
  rw [e] at a
  exact orderOf_eq_one_iff.mp ((((torus_prime C S p).pow_left n).of_dvd_left a).eq_one_of_dvd b)

theorem prime_index (p : ℕ) [CharP K p] : ¬p ∣ D.U.index := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n,m⟩ := IsPGroup.iff_card.mp (D.primary p)
  intro h
  have b : p^(n+1) ∣ Nat.card G := by
    rw [←D.U.index_mul_card,m,pow_succ']
    exact mul_dvd_mul h dvd_rfl
  have j := Sylow.prime_pow_dvd_card_normalizer b m
  rw [normalizer C,borel_card C S,m,pow_succ,
    Nat.mul_dvd_mul_iff_left (pow_pos (CharP.char_is_prime K p).pos n)] at j
  exact (CharP.char_is_prime K p).coprime_iff_not_dvd.mp (torus_prime C S p) j

def sylow (D : LocalData P K G) (C : D.roots.Cartan) (S : Shape P)
    (p : ℕ) [CharP K p] [Fact p.Prime] : Sylow p G :=
  (D.primary p).toSylow (prime_index C S p)

end LocalData

end QIso.Supplement.SimplyLaced
