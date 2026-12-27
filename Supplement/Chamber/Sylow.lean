import Supplement.Chamber.Normalizer
import Supplement.Recognition.Fixed

/-!
# The Sylow subgroups of the two halves

The torus order is prime to the characteristic. The positive
subgroup has prime-power order and a normalizer of coprime
relative index, so it is a Sylow subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
variable [Algebra F K] {L : Edge F K} {C : Coroots L G}

namespace Gallery
variable (D : Gallery C) [Finite G]

variable [Finite K] [Finite F]

omit [Finite G] in
theorem extend_char (F K : Type v) [Field F] [Field K] [Algebra F K]
    (p : ℕ) [CharP F p] : CharP K p := by
  constructor
  intro n
  rw [←CharP.cast_eq_zero_iff F p,←(algebraMap F K).injective.eq_iff,map_natCast,map_zero]

omit [Finite G] [Finite K] [Finite F] in
theorem field_units (E : Type v) [Field E] [Finite E] (p : ℕ) [CharP E p] :
    p.Coprime (Nat.card Eˣ) := by
  obtain ⟨n,m,r⟩ := Recognition.field_power (K := E) p
  have b : p ∣ Nat.card E := r.symm ▸ dvd_pow_self p m.ne'
  apply (CharP.char_is_prime E p).coprime_iff_not_dvd.mpr
  rw [Nat.card_units]
  intro x
  apply (CharP.char_is_prime E p).not_dvd_one
  apply (Nat.dvd_add_right x).mp
  rwa [Nat.sub_add_cancel (Nat.card_pos (α := E))]

omit [Finite G] in
theorem torus_card (C : Coroots L G) : Nat.card C.t.range = Nat.card (Kˣ × Fˣ) := by
  have i : Function.Injective C.t := by
    intro a b h
    apply L.coordinates.injective
    apply C.pinning.faithful
    change C.t (L.coordinates.symm (L.coordinates a)) = C.t (L.coordinates.symm (L.coordinates b))
    simpa using h
  exact Nat.card_congr (Equiv.ofInjective _ i).symm

omit [Finite G] in
theorem torus_prime (C : Coroots L G) (p : ℕ) [CharP F p] : p.Coprime (Nat.card C.t.range) := by
  letI := extend_char F K p
  rw [torus_card C,Nat.card_prod]
  exact Nat.coprime_mul_iff_right.mpr ⟨field_units K p,field_units F p⟩

theorem positive_power (p : ℕ) [CharP F p] : ∃ n, Nat.card D.U = p^n := by
  letI := extend_char F K p
  obtain ⟨i,_,e⟩ := Recognition.field_power (K := K) p
  obtain ⟨j,_,h⟩ := Recognition.field_power (K := F) p
  have a := D.divides
  rw [e,h,←pow_add,←pow_mul] at a
  obtain ⟨n,_,m⟩ := (Nat.dvd_prime_pow (CharP.char_is_prime F p)).mp a
  exact ⟨n,m⟩

theorem borel_card : Nat.card D.B = Nat.card D.U * Nat.card C.t.range := by
  apply product_card D.u_le D.t_le _ (fun _ => D.decomp)
  obtain ⟨p,h⟩ := CharP.exists F
  obtain ⟨n,e⟩ := D.positive_power p
  intro x m t
  have a : orderOf x ∣ Nat.card D.U :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,m⟩ : D.U))))
  have b : orderOf x ∣ Nat.card C.t.range :=
    orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,t⟩ : C.t.range))))
  rw [e] at a
  exact orderOf_eq_one_iff.mp ((((torus_prime C p).pow_left n).of_dvd_left a).eq_one_of_dvd b)

theorem prime_index (p : ℕ) [CharP F p] : ¬p ∣ D.U.index := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨n,m⟩ := D.positive_power p
  intro h
  have b : p^(n+1) ∣ Nat.card G := by
    rw [←D.U.index_mul_card,m,pow_succ']
    exact mul_dvd_mul h dvd_rfl
  have j := Sylow.prime_pow_dvd_card_normalizer b m
  rw [D.normalizer,D.borel_card,m,pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos (CharP.char_is_prime F p).pos n)] at j
  exact (CharP.char_is_prime F p).coprime_iff_not_dvd.mp (torus_prime C p) j

def sylow (p : ℕ) [CharP F p] [Fact p.Prime] : Sylow p G :=
  (IsPGroup.of_card (D.positive_power p).choose_spec).toSylow (D.prime_index p)

end Gallery

end QIso.Supplement.Hexagon
