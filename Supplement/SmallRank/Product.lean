import Supplement.SmallRank.Weights
import Supplement.SmallRank.Quadratic

/-!
# Central powers of two commuting subgroups

If a diagonal times a matrix in the linear subgroup is central, the
matrix is central in the linear subgroup. Its square is therefore
trivial. This argument takes place before passing to the quotient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open LowPolar Trim Hyperbolic
open _root_.Matrix (SpecialLinearGroup)

theorem central_square {a : SpecialLinearGroup (Fin 2) K}
    (z : a ∈ center (SpecialLinearGroup (Fin 2) K)) : a^2 = 1 := by
  obtain ⟨r,h,t⟩ := SpecialLinearGroup.mem_center_iff.mp z
  rw [Fintype.card_fin] at h
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow,SpecialLinearGroup.coe_one,←t,←map_pow,h,map_one]

variable [Finite K] {A : Chart O 2} {g : Recognition.Derived O} {c : K}

theorem Balanced.coset (u : Balanced A g c) (large : 3 < Nat.card K)
    (a : SpecialLinearGroup (Fin 2) K) : Commute g (block A large a) :=
  Subtype.ext (u.centralizes a).eq

theorem Balanced.central_part (u : Balanced A g c) (large : 3 < Nat.card K)
    (a : SpecialLinearGroup (Fin 2) K)
    (z : g * block A large a ∈ center (Recognition.Derived O)) :
    a^2 = 1 ∧ g^2 ∈ center (Recognition.Derived O) := by
  have inj : Function.Injective (linear A) :=
    (Trim.faithful A).comp (levi_injective O.s)
  have p : a ∈ center (SpecialLinearGroup (Fin 2) K) := by
    apply mem_center_iff.mpr
    intro b
    have l := mem_center_iff.mp z (block A large b)
    rw [←mul_assoc,←(u.coset large b).eq,mul_assoc,mul_assoc g] at l
    apply inj
    rw [map_mul,map_mul]
    exact congrArg Subtype.val (mul_left_cancel l)
  have r := central_square p
  have t := (center (Recognition.Derived O)).pow_mem z 2
  rw [(u.coset large a).mul_pow,←map_pow,r,map_one,mul_one] at t
  exact ⟨r,t⟩

theorem Balanced.dvd [Finite V] {b : fixedUnits O.s} (u : Balanced A g ((b.val : K)^2))
    (large : 4 < Nat.card K) (a : SpecialLinearGroup (Fin 2) K) (m : ℕ)
    (z : (g * block A (by omega) a)^m ∈ center (Recognition.Derived O)) :
    orderOf a ∣ 2*m ∧ orderOf b ∣ 8*m := by
  have h : 3 < Nat.card K := by omega
  rw [(u.coset h a).mul_pow,←map_pow] at z
  obtain ⟨p,q⟩ := (u.pow m).central_part h (a^m) z
  refine ⟨orderOf_dvd_of_pow_eq_one ?_,orderOf_dvd_of_pow_eq_one ?_⟩
  · rwa [mul_comm,pow_mul]
  apply Subtype.ext
  apply Units.ext
  change ((b.val : K)^ (8*m)) = 1
  have d := ((u.pow m).pow 2).collapse large q
  rwa [←pow_mul,←pow_mul,←pow_mul,show 2*(m*(2*2)) = 8*m by ring] at d

theorem divisor_bound {q r m : ℕ} (p : 1 < q) (s : r ∣ q-1) (d : q+1 ∣ 2*m)
    (t : r ∣ 8*m) (u : 0 < m) : (q+1)*r ≤ 16*m := by
  have g := Nat.dvd_sub (Nat.gcd_dvd_left (q+1) r) ((Nat.gcd_dvd_right (q+1) r).trans s)
  rw [show q+1-(q-1) = 2 by omega] at g
  have h : q+1 ∣ 8*m := d.trans ⟨4,by ring⟩
  rw [←Nat.gcd_mul_lcm]
  exact (Nat.mul_le_mul (Nat.le_of_dvd (by decide) g)
    (Nat.le_of_dvd (by omega) (Nat.lcm_dvd h t))).trans_eq (by ring)

theorem joint_order [Finite T] [Finite V] (A : Chart O 2) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, (Nat.card K+1) * Nat.card (fixedUnits O.s) ≤ 16 * orderOf t := by
  obtain ⟨a,k⟩ := nonsplit K
  obtain ⟨b,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := fixedUnits O.s)
  obtain ⟨g,u⟩ := balanced A b.val ((divU_iff _ _).mp b.property)
  let l := g * block A (by omega) a
  let π := QuotientGroup.mk' (center (Recognition.Derived O))
  let t := e.symm (π l)
  have m : l^orderOf t ∈ center (Recognition.Derived O) := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply e.symm.injective
    change e.symm (π (l^orderOf t)) = e.symm 1
    rw [map_pow,map_pow,map_one]
    exact pow_orderOf_eq_one t
  obtain ⟨x,y⟩ := u.dvd (b := b) large a (orderOf t) m
  rw [k] at x
  rw [h] at y
  have s := (fixedUnits O.s).card_subgroup_dvd_card
  rw [Nat.card_units] at s
  exact ⟨t,divisor_bound (by omega) s x y (orderOf_pos _)⟩

end QIso.Supplement.SmallRank
