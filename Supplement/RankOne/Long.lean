import Supplement.RankOne.Squares
import Supplement.LowPolar.Split

/-!
# A nonzero central direction in a split plane

Pass from the partner coefficient to the coefficient in the
translation formula using the involution. Commuting with a
fixed diagonal multiplies the latter by the square of the
diagonal minus one.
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

theorem partner_parameter (P : Pair O) (s : SplitCase O) :
    ∃ c, c ≠ 0 ∧ Recognition.Admissible O c := by
  rcases s with ⟨c,h⟩|t
  · have n : ¬ O.s.Skew := fun l => h (l.identity c)
    unfold Parabolic.Shape.Skew at n
    push_neg at n
    obtain ⟨a,p⟩ := n
    exact ⟨_,p,by rw [map_add,O.s.star_star,add_comm],
      fun m => (h ((O.extra m).1.identity c)).elim⟩
  have u := O.vanishes (t (P.v + (1 : K) • P.u))
  exact ⟨_,one_ne_zero,(admissible_iff (O := O) ⟨P.uu,P.qu⟩ ⟨P.vv,P.qv⟩ P.vu 1).mp u⟩

theorem to_long (k : Recognition.Admissible O a) : PolarPair.Admits O (O.s.σ a) := by
  refine ⟨?_,fun m => by rw [k.2 m,map_zero]⟩
  rw [O.s.invol,mul_comm]
  exact k.1

theorem direction (P : Pair O) (s : SplitCase O) :
    ∃ d, d ≠ 0 ∧ PolarPair.Admits O d := by
  obtain ⟨a,n,k⟩ := partner_parameter P s
  exact ⟨_,(map_ne_zero O.s.σ).mpr n,to_long k⟩

theorem times (m : PolarPair.Admits O d) (f : O.s.σ a = a) :
    PolarPair.Admits O (d*a) := by
  refine ⟨by rw [map_mul,m.equation,f,mul_right_comm],fun h => ?_⟩
  rw [m.marked h,zero_mul]

theorem ratio {t : K} (m : PolarPair.Admits O d) (k : PolarPair.Admits O t) :
    O.s.σ (t/d) = t/d := by
  rw [map_div₀,m.equation,k.equation,mul_div_mul_right _ _ (eta_ne O)]

theorem long_at [Finite V] [Finite K] (P : Pair O) (large : 16 < Nat.card K)
    (m : PolarPair.Admits O d) : HasLong (Recognition.Derived O) O P.u d := by
  have c := field_square O.s
  obtain ⟨x,p⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := fixedUnits O.s)
  have z : (x.val : K)^2 ≠ 1 := by
    intro e
    have n : x^2 = 1 := Subtype.ext (Units.ext (by
      rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val,e]; rfl))
    have l : Nat.card (fixedUnits O.s) ≤ 2 :=
      p.ge.trans (orderOf_le_of_pow_eq_one (by decide) n)
    exact large.not_ge (c.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ l) _).trans (by decide)))
  have b := (divU_iff _ _).mp x.property
  let t := (x.val : K)^2 - 1
  have ft : O.s.σ t⁻¹ = t⁻¹ := by unfold t; rw [map_inv₀,map_sub,map_pow,b,map_one]
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  obtain ⟨g,h,l⟩ := (times m ft).realize s
  have j := preserve P x.val b
  have r := l.conj j
  rw [LowPolar.first] at r
  have u := r.scale.slide.difference l.slide s (O.B.zero_right _)
  have e : d*t⁻¹*(x.val : K)*O.s.σ x.val - d*t⁻¹ = d := by
    rw [b,mul_assoc,←sq,←mul_sub_one]
    exact inv_mul_cancel_right₀ (sub_ne_zero.mpr z) d
  rw [e] at u
  exact ⟨_,Subgroup.commutator_mem_commutator j h,u⟩

end QIso.Supplement.RankOne
