import Supplement.SmallWitt.Generation
import Supplement.PlaneDesign.Parity

/-!
# A Sylow five normalizer on eleven letters

The cycle structure gives a divisor of two hundred. The group
order and the Sylow congruence determine the exact value.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

section
variable {G : Type v} [Group G] [Finite G]

variable {X : Type u} [MulAction G X] [Finite X] [FaithfulSMul G X]

theorem Eleven.five_normalizer (D : Eleven G X) {H : Subgroup G}
    (a : Nat.card H = 5) : Nat.card H.normalizer = 20 := by
  obtain ⟨P,c⟩ := as_sylow a (by rw [D.order]; decide)
  obtain ⟨k,_,h,t⟩ := divisor X a
  rw [D.size,D.single a] at h
  rw [D.single a,show k=2 by omega] at t
  have m := Nat.dvd_gcd t H.normalizer.card_subgroup_dvd_card
  rw [D.order] at m
  have l := Nat.le_of_dvd (by decide : 0 < 40) m
  have e := card_dvd_of_le H.le_normalizer
  rw [a] at e
  obtain ⟨u,v⟩ := e
  have r := H.normalizer.index_mul_card
  rw [v,D.order] at r
  have i := residue P
  rw [c] at i
  have p := quotient_residue (n := 1584) (by decide) (by decide) r i
  unfold Nat.ModEq at p
  omega

end

/-!
## The centralizer of a five subgroup on eleven letters

An involution commuting with a generator would move whole five
cycles. Their total size would have to be a positive multiple
of twenty.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem centralizer (H : Subgroup G) (a : Nat.card H = 5) :
    Subgroup.centralizer (H : Set G) = H := by
  let C := Subgroup.centralizer (H : Set G)
  have i : C ≤ H.normalizer := by
    intro g l
    apply mem_normalizer_fintype
    intro x t
    rw [←(mem_centralizer_iff.mp l x t),mul_inv_cancel_right]
    exact t
  have n : ¬2 ∣ Nat.card C := by
    intro h
    obtain ⟨g,b⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 h
    obtain ⟨x,w,e⟩ := prime_generator a
    have m : x ∈ H := e.symm ▸ mem_zpowers x
    have q := no_centralizer (Signed.even D.signed) (by rw [D.size]; decide) (by decide) a
      (D.single a).le ((Subgroup.orderOf_coe g).trans b) (i g.property) x m
      (show Commute g.val x from (mem_centralizer_iff.mp g.property x m).symm)
    rw [q,orderOf_one] at w
    omega
  have v := card_dvd_of_le i
  rw [D.five_normalizer a] at v
  have y := Nat.prime_two.coprime_iff_not_dvd.mpr n
  have k : Nat.card C ∣ 5 := (y.pow_left 2).symm.dvd_of_dvd_mul_left v
  letI := isCyclic_of_prime_card a
  letI := IsCyclic.commGroup (α := H)
  exact (Subgroup.eq_of_le_of_card_ge H.le_centralizer
    (by rw [a]; exact Nat.le_of_dvd (by decide) k)).symm

theorem commutes {g h : G} (a : orderOf g = 5) (q : Commute h g) :
    h ∈ zpowers g := by
  have m := D.centralizer _ ((Nat.card_zpowers g).trans a)
  rw [←m]
  exact fun _ t => by
    obtain ⟨n,rfl⟩ := t
    exact (q.zpow_right n).symm.eq

end Eleven

end

/-!
## Conjugating a generator of order five to its square

The centralizer accounts for all five elements of the kernel,
so all four automorphisms are attained.
-/
section
variable {G : Type v} [Group G] {X : Type u} [MulAction G X]

namespace Eleven
variable (D : Eleven G X) [Finite X]
include D
variable [Finite G] [FaithfulSMul G X]

theorem doubles {g : G} (a : orderOf g = 5) : ∃ t : G, t*g*t⁻¹ = g^2 := by
  let H := zpowers g
  have c : Nat.card H = 5 := (Nat.card_zpowers g).trans a
  let f := H.normalizerMonoidHom
  have k : Nat.card f.ker = 5 := by
    dsimp [f]
    rw [normalizerMonoidHom_ker,D.centralizer H c]
    exact (Nat.card_congr (subgroupOfEquivOfLe H.le_normalizer).toEquiv).trans c
  letI : IsCyclic H := isCyclic_of_prime_card c
  have s : f.range = ⊤ := by
    apply eq_top_of_card_eq
    rw [IsCyclic.card_mulAut,c,Nat.totient_prime (by decide : Nat.Prime 5)]
    have j := f.ker.index_mul_card
    rw [index_ker,k,D.five_normalizer c] at j
    omega
  letI := IsCyclic.commGroup (α := H)
  let σ : MulAut H :=
    { toEquiv := powCoprime (n := 2) (G := H) (by rw [c]; decide)
      map_mul' := fun x y => mul_pow x y 2 }
  obtain ⟨t,e⟩ := (show σ ∈ f.range by rw [s]; trivial)
  exact ⟨t.val,congrArg Subtype.val (DFunLike.congr_fun e (⟨g,mem_zpowers g⟩ : H))⟩

end Eleven

end

end QIso.Supplement.Witt
