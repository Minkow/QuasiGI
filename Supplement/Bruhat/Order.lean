import Supplement.Bruhat.Chambers

/-!
# Counting the cells and automorphisms

For each realized inversion set use just one lift. Two words
with the same inversion set differ by a diagonal element, which
is absorbed on the right. Counting all subsets costs at most
one field parameter for each positive root.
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
variable {D} (C : D.roots.Cartan)
include C

theorem count_cells : Nat.card G ≤ Nat.card D.U * (2^P.positiveRoots.card * Nat.card D.B) := by
  let T := P.positiveRoots.powerset.filter fun s => ∃ t, P.invs t = s
  have a : ∀ l, P.invs l ∈ T := fun l =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (P.invs_subset l),l,rfl⟩
  choose r e using fun s : ↥T => (Finset.mem_filter.mp s.property).2
  let f : D.U × ↥T × D.B → G := fun x => x.1.val * D.n (r x.2.1) * x.2.2.val
  have h : Function.Surjective f := by
    intro g
    obtain ⟨u,b,l,c,m,rfl⟩ := cover C g
    let s : ↥T := ⟨P.invs l,a l⟩
    have k := agreement C (P.unique_word D.obtuse (e s).symm)
    have v := D.B.mul_mem (mem_sup_right k) m
    refine ⟨(⟨u,b⟩,s,⟨_,v⟩),?_⟩
    change u * D.n (r s) * ((D.n (r s))⁻¹ * D.n l * c) = _
    group
  have t : Nat.card ↥T ≤ 2 ^ P.positiveRoots.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,←Finset.card_powerset]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have b := Nat.card_le_card_of_surjective _ h
  rw [Nat.card_prod,Nat.card_prod] at b
  exact b.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t))

variable (S : Shape P)
include S

theorem order : Nat.card G ≤ Nat.card K ^ (3*P.positiveRoots.card + Nat.card I) := by
  have a : 2 ≤ Nat.card K := Finite.one_lt_card
  have b := count_cells C
  rw [borel_card C S] at b
  refine b.trans ((Nat.mul_le_mul D.upper_order (Nat.mul_le_mul (Nat.pow_le_pow_left a _)
    (Nat.mul_le_mul D.upper_order (torus_bound C S)))).trans_eq ?_)
  simp only [←pow_add]
  congr 1
  omega

theorem automorphisms :
    Nat.card (MulAut G) ≤ Nat.card K ^ (3*P.positiveRoots.card + 3*Nat.card I) := by
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨E⟩ := chambers C S p
  have t := E.permutes.square_bound (D.small S) p
  rw [Finset.prod_const,Finset.card_univ,←Nat.card_eq_fintype_card,←pow_mul] at t
  have b := E.index.trans (Nat.le_of_dvd Nat.card_pos E.torus.index_dvd_card)
  rw [←E.both.index_mul_card]
  apply (Nat.mul_le_mul (b.trans (order C S)) t).trans_eq
  rw [←pow_add]
  congr 1
  omega

end LocalData

end QIso.Supplement.SimplyLaced
