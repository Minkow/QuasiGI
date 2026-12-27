import Supplement.SmallWitt.Five

/-!
# A lower bound of twenty in every subgroup containing a squaring element

The induced automorphism of a group of order five has order
four, since its square takes a generator to the fourth power.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] [Finite G]

theorem square_normalizes {t g : G} (b : t*g*t⁻¹ = g^2) :
    t ∈ (zpowers g).normalizer := by
  let C := zpowers g
  apply mem_normalizer_fintype
  rintro _ ⟨n,rfl⟩
  change MulAut.conj t (g ^ n) ∈ C
  rw [map_zpow,MulAut.conj_apply,b]
  exact C.zpow_mem (C.pow_mem (mem_zpowers g) _) _

theorem square_multiple {t g : G} (a : orderOf g = 5) (b : t*g*t⁻¹ = g^2) :
    20 ∣ Nat.card (zpowers g).normalizer := by
  let C := zpowers g
  have c : Nat.card C = 5 := (Nat.card_zpowers g).trans a
  letI : IsCyclic C := isCyclic_of_prime_card c
  have h := square_normalizes b
  let u : C.normalizer := ⟨t,h⟩
  let σ := C.normalizerMonoidHom u
  let x : C := ⟨g,mem_zpowers g⟩
  have e : σ x = x^2 := Subtype.ext b
  have n : σ^2 ≠ 1 := by
    intro m
    have w : σ (σ x) = x := DFunLike.congr_fun (show σ*σ = 1 by rwa [←sq]) x
    rw [e,map_pow,e,←pow_mul] at w
    have z : g ^ 4 = g := congrArg Subtype.val w
    have q : g ^ 3 = 1 := mul_right_cancel (show g^3*g = 1*g by rw [←pow_succ,z,one_mul])
    have d := orderOf_dvd_of_pow_eq_one q
    rw [a] at d
    omega
  have r := _root_.orderOf_dvd_natCard σ
  rw [IsCyclic.card_mulAut,c,Nat.totient_prime (by decide : Nat.Prime 5)] at r
  have y : orderOf σ = 4 := by
    obtain ⟨i,l,k⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show orderOf σ ∣ 2^2 from r)
    by_cases j : i=2
    · rw [k,j]; decide
    exact (n (orderOf_dvd_iff_pow_eq_one.mp
      (by rw [k]; exact pow_dvd_pow 2 (by omega : i ≤ 1)))).elim
  have p := (orderOf_map_dvd C.normalizerMonoidHom u).trans (_root_.orderOf_dvd_natCard u)
  change orderOf σ ∣ _ at p
  have v := card_dvd_of_le C.le_normalizer
  rw [y] at p
  rw [c] at v
  exact Nat.lcm_dvd p v

end

/-!
## The five and eleven normalizers generate

Inside the eleven-letter group, a subgroup with a factor eleven,
a generator of order five and a squaring element has full five
normalizer. The two Sylow congruences then leave only index one.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem square_full {K : Subgroup G} (u : 11 ∣ Nat.card K)
    {g t : G} (a : orderOf g = 5) (b : t*g*t⁻¹ = g^2) (v : g ∈ K) (w : t ∈ K) :
    K = ⊤ := by
  let x : K := ⟨g,v⟩
  have h : orderOf x = 5 := (Subgroup.orderOf_coe x).symm.trans a
  have d := square_multiple h (t := (⟨t,w⟩ : K)) (Subtype.ext b)
  have c : Nat.card (zpowers x) = 5 := (Nat.card_zpowers _).trans h
  have m := normalizer_mono (zpowers x)
  rw [D.five_normalizer ((card_map_of_injective K.subtype_injective).trans c)] at m
  have p : ¬5^2 ∣ Nat.card G := by rw [D.order]; decide
  obtain ⟨P,e⟩ := as_sylow c (fun z => p (z.trans K.card_subgroup_dvd_card))
  obtain ⟨Q,j⟩ := as_sylow ((card_map_of_injective K.subtype_injective).trans c) p
  obtain ⟨k,y⟩ := matched_normalizer K Q P
    (show Nat.card Q.toSubgroup.normalizer = 20 by
      rw [j]; exact D.five_normalizer ((card_map_of_injective K.subtype_injective).trans c))
    (by rw [e]; exact Nat.dvd_antisymm m d)
  obtain ⟨l,n⟩ := retain_eleven (by rw [D.size]; decide : Nat.card X ≤ 12)
    (by rw [D.order]; decide : Nat.card G ≡ 55 [MOD 121]) ((by decide : 2 ∣ 20).trans k) u
  obtain ⟨s,f⟩ : 220 ∣ Nat.card K := Nat.lcm_dvd k l
  have q := K.index_mul_card
  rw [f,D.order,mul_left_comm] at q
  have t := Nat.le_of_dvd (by decide : 0 < 36) (show K.index ∣ 36 from ⟨s,by omega⟩)
  apply index_eq_one.mp
  unfold Nat.ModEq at n y
  omega

end Eleven

end

/-!
## Identifying a copy of the eleven-letter stabilizer

Prescribe a subgroup of order eleven and an element of order
five in its normalizer. Inside any copy containing the two,
each element that conjugates the latter to its square determines
the entire copy.
-/
section
variable {G : Type v} [Group G] {P L K : Subgroup G} {g t : G}

def Determined (P : Subgroup G) (g : G) (L : Subgroup G) : Prop :=
  (∃ t ∈ L, t*g*t⁻¹ = g^2) ∧
  ∀ ⦃t⦄, t ∈ L → t*g*t⁻¹ = g^2 →
    ∀ ⦃K : Subgroup G⦄, P ≤ K → g ∈ K → t ∈ K → L ≤ K

variable {H : Type w} [Group H] [Finite H] {X : Type u} [MulAction H X]
  [Finite X] [FaithfulSMul H X]

theorem Eleven.determined (D : Eleven H X) (φ : H →* G) (i : Function.Injective φ)
    (c : Nat.card P = 11) (p : P ≤ φ.range)
    (a : orderOf g = 5) (q : g ∈ φ.range) :
    Determined P g φ.range := by
  obtain ⟨x,rfl⟩ := q
  have h := (orderOf_injective _ i x).symm.trans a
  constructor
  · obtain ⟨y,b⟩ := D.doubles h
    exact ⟨φ y,⟨y,rfl⟩,by rw [←map_inv,←map_mul,←map_mul,b,map_pow]⟩
  rintro _ ⟨y,rfl⟩ b K m u v
  have l : P ≤ (K.comap φ).map φ := by
    intro z j
    obtain ⟨w,e⟩ := p j
    exact ⟨w,show φ w ∈ K by rw [e]; exact m j,e⟩
  have k := card_dvd_of_le l
  rw [card_map_of_injective i,c] at k
  have r := D.square_full k h (t := y)
    (i (by rw [map_mul,map_mul,map_inv,b,map_pow])) u v
  rintro _ ⟨w,rfl⟩
  exact (show w ∈ K.comap φ by rw [r]; trivial)

end

end QIso.Supplement.Witt
