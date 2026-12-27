import Supplement.PlaneAction.Sylow
import Supplement.PlaneAction.Recognition

/-!
# Two bounds for the outer group

An inner automorphism acts on the recognized letters by its
original permutation. Its fixed set is therefore known before
taking the normalizer in the full automorphism group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable [Finite G] [Finite X] [FaithfulSMul G X]

theorem Recognized.divisor (R : Recognized G X) {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (s : Nat.card P = p) :
    ∃ k : ℕ, Nat.card (Fix P.toSubgroup X) + k*p = Nat.card X ∧
      Nat.card (P.toSubgroup.map MulAut.conj).normalizer ∣ (p-1) *
        ((Nat.card (Fix P.toSubgroup X)).factorial * p^k * k.factorial) := by
  letI := MulAction.compHom X R.letters
  haveI : FaithfulSMul (MulAut G) X := ⟨fun {_ _} h => R.injective (Equiv.ext h)⟩
  have c := (card_map_of_injective R.conj_injective).trans s
  have f : Fix (P.toSubgroup.map MulAut.conj) X = Fix P.toSubgroup X := by
    ext x
    constructor
    · intro m g
      exact (R.inner g.val x).symm.trans (m ⟨_,g.val,g.property,rfl⟩)
    rintro m ⟨_,g,w,rfl⟩
    exact (R.inner g x).trans (m ⟨g,w⟩)
  obtain ⟨k,_,v,d⟩ := Witt.divisor X c
  rw [f] at v d
  exact ⟨k,v,d⟩

namespace Plane
variable (D : Plane G X)
include D

theorem out_dvd : Nat.card (Factors.Out G) ∣ 4 := by
  let P : Sylow 7 G := Classical.choice inferInstance
  let Q : Sylow 11 G := Classical.choice inferInstance
  have a : Nat.card (Factors.Out G) ∣ 588 := by
    apply D.recognized.outer_card
    apply sylow_bound P
    rw [D.n7]
    obtain ⟨k,v,d⟩ := D.recognized.divisor P (D.c7 P)
    have f : Nat.card (Fix P.toSubgroup X) = 1 := D.fixed (D.c7 P) (by decide)
    rw [f,D.size] at v
    rw [f,show k=3 by omega] at d
    exact d
  have b : Nat.card (Factors.Out G) ∣ 44 := by
    apply D.recognized.outer_card
    apply sylow_bound Q
    rw [D.n11]
    obtain ⟨k,v,d⟩ := D.recognized.divisor Q (D.c11 Q)
    have f : Nat.card (Fix Q.toSubgroup X) = 0 := D.fixed (D.c11 Q) (by decide)
    rw [f,D.size] at v
    rw [f,show k=2 by omega] at d
    exact d
  exact Nat.dvd_gcd a b

end Plane

end QIso.Supplement.Witt
