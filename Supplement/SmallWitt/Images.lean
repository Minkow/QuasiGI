import Supplement.SmallWitt.Square
import Supplement.SmallWitt.Twelve

/-!
# A common normalizer in all images

Fix a Sylow subgroup of order eleven. Its normalizer fixes the
unique fixed letter. Automorphisms preserving the Sylow subgroup
therefore keep the normalizer inside every image of that letter
stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]
variable {P : Sylow 11 G} {z : X}

theorem shared (n : P.toSubgroup.normalizer ≤ stabilizer G z)
    {L : Subgroup G} (h : L ∈ orbit (stabilizer (MulAut G) P) (stabilizer G z)) :
    P.toSubgroup.normalizer ≤ L := by
  obtain ⟨a,rfl⟩ := h
  have e : a.val • P.toSubgroup = P.toSubgroup :=
    congrArg Sylow.toSubgroup (mem_stabilizer_iff.mp a.property)
  have b : a.val • P.toSubgroup.normalizer = P.toSubgroup.normalizer := by
    change P.toSubgroup.normalizer.map a.val.toMonoidHom = _
    rw [map_normalizer_eq_of_bijective _ a.val.bijective]
    exact congrArg Subgroup.normalizer e
  exact b.ge.trans (aut_le a.val n)

namespace Twelve
variable (D : Twelve G X) [Finite X] [Finite G] [FaithfulSMul G X]
include D

omit [Finite X] [FaithfulSMul G X] in
theorem c11 (P : Sylow 11 G) : Nat.card P = 11 :=
  once P (by rw [D.order]; decide) (by rw [D.order]; decide)

theorem n11 (P : Sylow 11 G) : Nat.card P.toSubgroup.normalizer = 55 :=
  fifty_five (by rw [D.size] : Nat.card X ≤ 12) (by rw [D.order]; decide) P

theorem fixed (P : Sylow 11 G) : ∃ z : X, P.toSubgroup.normalizer ≤ stabilizer G z := by
  obtain ⟨k,l,v,_⟩ := divisor X (D.c11 P)
  rw [D.size] at v
  obtain ⟨⟨z,h⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Fix P.toSubgroup X))).1
  exact ⟨z,fun _ m => mem_stabilizer_iff.mpr
    (fixes_singleton (by omega : Nat.card (Fix P.toSubgroup X) ≤ 1) m h)⟩

theorem determined {g : G} (n : P.toSubgroup.normalizer ≤ stabilizer G z)
    (a : orderOf g = 5) (v : g ∈ P.toSubgroup.normalizer) {L : Subgroup G}
    (b : L ∈ orbit (stabilizer (MulAut G) P) (stabilizer G z)) :
    Determined P.toSubgroup g L := by
  have j := shared n b
  obtain ⟨α,rfl⟩ := b
  let φ := α.val.toMonoidHom.comp (stabilizer G z).subtype
  have e : φ.range = α • stabilizer G z := by
    unfold φ
    rw [MonoidHom.range_comp,range_subtype]
    rfl
  haveI := faithful_remainder G z
  change P.toSubgroup.normalizer ≤ α • stabilizer G z at j
  change Determined P.toSubgroup g (α • stabilizer G z)
  rw [←e] at j ⊢
  exact (D.derived z).determined φ (α.val.injective.comp (stabilizer G z).subtype_injective)
    (D.c11 P) (P.toSubgroup.le_normalizer.trans j) a (j v)

end Twelve

end

/-!
## There are at most two images through the Sylow normalizer

A generator of order five fixes two letters. Record where a
squaring element sends the distinguished one. Equal records make
the ratio centralize the generator inside the eleven-letter
stabilizer. The ratio is therefore a power of that generator.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Twelve
variable (D : Twelve G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]
variable {P : Sylow 11 G} {z : X} {g t u : G}

theorem same_record (a : orderOf g = 5) (f : g • z = z)
    (b : t*g*t⁻¹ = g^2) (c : u*g*u⁻¹ = g^2) (e : t • z = u • z) :
    t⁻¹*u ∈ zpowers g := by
  let H := stabilizer G z
  let x : H := ⟨g,mem_stabilizer_iff.mpr f⟩
  let y : H := ⟨t⁻¹*u,mem_stabilizer_iff.mpr (by rw [mul_smul,←e,inv_smul_smul])⟩
  have m : Commute y x := by
    apply Subtype.ext
    change t⁻¹*u*g = g*(t⁻¹*u)
    apply mul_right_cancel (b := u⁻¹)
    rw [mul_assoc t⁻¹,←mul_assoc g,mul_assoc t⁻¹,mul_assoc (g*t⁻¹),
      mul_inv_cancel,mul_one,c,←b,←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul]
  haveI := faithful_remainder G z
  obtain ⟨i,w⟩ := (D.derived z).commutes ((Subgroup.orderOf_coe x).symm.trans a) m
  exact ⟨i,congrArg Subtype.val w⟩

theorem two (n : P.toSubgroup.normalizer ≤ stabilizer G z) :
    Nat.card (orbit (stabilizer (MulAut G) P) (stabilizer G z)) ≤ 2 := by
  obtain ⟨a,b⟩ := exists_prime_orderOf_dvd_card' (G := P.toSubgroup.normalizer) 5
    (by rw [D.n11]; decide)
  let g := a.val
  have c : orderOf g = 5 := (Subgroup.orderOf_coe a).trans b
  let O := orbit (stabilizer (MulAut G) P) (stabilizer G z)
  have h (L : O) := D.determined n c a.property L.property
  choose t k w using fun L : O => (h L).1
  have f : g • z = z := mem_stabilizer_iff.mp (n a.property)
  let r : O → Fix (zpowers g) X := fun L =>
    ⟨t L • z,keeps (by rw [fixed_generator]; exact f) (square_normalizes (w L))⟩
  have j : Function.Injective r := by
    intro L K m
    have v := shared n K.property
    have y := v a.property
    have q : (t L)⁻¹ * t K ∈ K.val :=
      zpowers_le.mpr y (D.same_record c f (w L) (w K) (congrArg Subtype.val m))
    have u : t L ∈ K.val := by
      simpa using K.val.mul_mem (k K) (K.val.inv_mem q)
    have i := (h L).2 (k L) (w L) (P.toSubgroup.le_normalizer.trans v) y u
    have s (J : O) : Nat.card J.val = 7920 := by
      obtain ⟨α,e⟩ := J.property
      rw [←e]
      exact (aut_card α.val _).trans (D.point_order z)
    exact Subtype.ext (Subgroup.eq_of_le_of_card_ge i (by rw [s L,s K]))
  exact (Nat.card_le_card_of_injective _ j).trans_eq (D.five_fixed ((Nat.card_zpowers _).trans c))

end Twelve

end

end QIso.Supplement.Witt
