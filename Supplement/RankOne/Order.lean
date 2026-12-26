import Supplement.RankOne.Determinant
import Supplement.RankOne.Long
import Supplement.LowPolar.Six
import Supplement.FullDegree.Scalar

/-!
# A ninth power of the fixed-field order

In dimension three fixing the pair kills the derived stabilizer.
In dimension four with the identity involution and a nonzero
norm, the width is one even in the marked case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

theorem width_bound [Finite K] (O : Model K V) :
    width O ≤ Nat.card (fixedUnits O.s) + 1 := by
  by_cases h : ∃ d : Parameters O, d.val ≠ 0
  · obtain ⟨d,n⟩ := h
    let f (t : Parameters O) : {x : K // O.s.σ x = x} :=
      ⟨O.s.σ t.val / O.s.σ d.val,ratio (to_long d.property) (to_long t.property)⟩
    have i : Function.Injective f := by
      intro t u e
      apply Subtype.ext
      apply O.s.σ.injective
      exact (div_left_inj' ((map_ne_zero _).mpr n)).mp (congrArg Subtype.val e)
    exact (Nat.card_le_card_of_injective f i).trans (from_fixed O.s)
  push_neg at h
  haveI : Subsingleton (Parameters O) := ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩
  haveI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
  rw [width,Nat.card_unique]
  exact Nat.succ_pos _

theorem width_one (f : ∀ x, O.s.σ x = x) (h : ¬ FullDegree.Flat O) : width O = 1 := by
  have c (x : Parameters O) : x.val = 0 := by
    by_contra n
    have t : O.marked = false := Bool.eq_false_iff.mpr (fun m => n (x.property.2 m))
    have k : x.val = O.s.η * O.s.σ x.val := x.property.1
    rw [f] at k
    have b : O.s.η = 1 := mul_right_cancel₀ n (k.symm.trans (one_mul _).symm)
    obtain ⟨q,p⟩ := O.plain t
    apply h
    intro v
    obtain ⟨a,l⟩ := p v
    change O.B v v + a - O.s.η * O.s.σ a = 0 at l
    rw [b,f,one_mul,add_sub_cancel_right] at l
    exact ⟨l,by rw [q]; rfl⟩
  haveI : Subsingleton (Parameters O) := ⟨fun x y => Subtype.ext ((c x).trans (c y).symm)⟩
  haveI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
  exact Nat.card_unique

variable [Finite V] [Finite K]

theorem nine (P : Pair O) (e : T ≃* Projectivization (fullGroup O))
    (lo : 2 ≤ finrank K V) (hi : finrank K V ≤ 4)
    (four : finrank K V = 4 → (∀ x, O.s.σ x = x) ∧ ¬ FullDegree.Flat O) :
    Nat.card T ≤ (Nat.card (fixedUnits O.s)+1)^9 := by
  let r := Nat.card (fixedUnits O.s)+1
  have k := field_square O.s
  by_cases dim : finrank K V = 2
  · have t := LowPolar.triangular (d := 3) e (by rw [dim])
    refine t.trans ((Nat.pow_le_pow_left k _).trans ?_)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have m := counting P e
  by_cases z : finrank K V = 3
  · rw [z,small_plane P z,mul_one,show (3:ℕ) - 2 = 1 from rfl,pow_one] at m
    refine m.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left k _)
      (Nat.mul_le_mul k (width_bound O))).trans ?_)
    change (r^2)^3*(r^2*r) ≤ r^9
    exact le_of_eq (by ring)
  have u : finrank K V = 4 := by omega
  obtain ⟨s,h⟩ := four u
  rw [u,width_one s h,mul_one] at m
  refine m.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (big_plane P u))).trans ?_)
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_left (field_size _ s) _

end QIso.Supplement.RankOne
