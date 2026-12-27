import Supplement.MixedDimension.Log
import Quasigroup.CallCostExponent
import Supplement.MixedDimension.Receipt
import Quasigroup.DigitTraceComplete

/-!
# Two counts at the input order
-/

/-!
## Add the two observed counters before bounding fees

A matrix request made at a failed digit is included. The original
mixed fee already includes reserves. We retain it, charging at
most one extra bit for both matrix counters together.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open DigitTrace CallCost PositionScan PrimeCuts
universe u
variable {k h i n d z L : ℕ}

theorem Bound.matrix {x : Log n ⟨k,2^(22*h)⟩}
    (p : Bound x (2^i*2^(39*h))) (pos : 0 < h) :
    x.detail.requests + x.detail.work ≤ n*(2^i*2^(62*h)) := by
  obtain ⟨a,b⟩ := p.totals
  refine (Nat.add_le_add a b).trans ?_
  rw [←Nat.mul_add,←pow_add]
  apply Nat.mul_le_mul_left
  have le : 2^(i+39*h) ≤ 2^(i+61*h) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.add_le_add_right le _).trans ?_
  rw [←two_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Bound.count {x : Log n ⟨2^i*2^(112*h),2^(22*h)⟩}
    (p : Bound x (2^i*2^(39*h))) (pos : 0 < h) (t : ℕ) :
    t + n + x.fees.sum + x.detail.requests + x.detail.work ≤
      (t+n)*(2^i*2^(112*h+1)) := by
  have a : x.fees.sum ≤ (t+n)*(2^i*2^(112*h)) :=
    (show x.fees.sum ≤ n*(2^i*2^(112*h)) from x.total).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have b := (p.matrix pos).trans (Nat.mul_le_mul_right _ (Nat.le_add_left n t))
  have k : (t+n) + x.detail.requests + x.detail.work ≤ (t+n)*(2^i*2^(112*h)) := by
    rw [Nat.add_assoc]
    have g : t+n ≤ (t+n)*(2^i*1) := Nat.le_mul_of_pos_right _ (by positivity)
    refine (Nat.add_le_add g b).trans ?_
    rw [←Nat.mul_add,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    have r : 1 ≤ 2^(62*h) := one_le_pow₀ (by decide)
    refine (Nat.add_le_add_right r _).trans ?_
    rw [←two_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,mul_two,Nat.mul_add,Nat.mul_add]
  omega

theorem accumulated {x : Log n ⟨2^i*2^(112*h),2^(22*h)⟩}
    (p : Bound x (2^i*2^(39*h))) (pos : 0 < h) {t e : ℕ} (given : t+n ≤ 2^e) :
    t + n + x.fees.sum + x.detail.requests + x.detail.work ≤
      2^(e+i+1+112*h) := by
  refine (p.count pos t).trans ((Nat.mul_le_mul_right _ given).trans_eq ?_)
  rw [←pow_add,←pow_add]
  congr 1
  omega

end QIso.Supplement.DigitRequests

end

/-!
## The existing rank condition absorbs the ceiling

Here the scale is used only when the rank test holds. Thus
`costLog n` is already at least 43, so there is no need to
double first the logarithm and then its rounded power.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests
open PrimeCuts PositionScan Clifford
variable {c z L B n C : ℕ} {ε : ℝ}
set_option maxHeartbeats 1400000

theorem slack (big : 2 ≤ n) (P : Parameters c (costLog n) z L B) (sm : ε ≤ FlagRun.σ) :
    8*((units (L*costLog n):ℝ)+1) ≤ 9*(L:ℝ)^2*(Real.logb 2 n)^((2:ℝ)-ε) := by
  have D : 43 ≤ costLog n :=
    (Nat.le_mul_of_pos_right 43 P.positive).trans
      ((Nat.mul_le_mul_right z (by omega : 43 ≤ 16*costLog (B*(costLog n)^2)+43)).trans P.rank)
  let y := Real.logb 2 n
  let t : ℝ := 2-FlagRun.σ
  have large : (43:ℝ) ≤ costLog n := by exact_mod_cast D
  have g : (costLog n:ℝ) ≤ 1+y := cost_upper (by omega)
  have yp : 40 ≤ y := by linarith
  have yo : 1 ≤ y := by linarith
  have yp' : 0 < y := by linarith
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast P.size
  have tp : 0 ≤ t := by norm_num [t,FlagRun.σ]
  let Y := (L:ℝ)^2*y^((2:ℝ)-ε)
  have base : 40 ≤ Y := by
    have h : 1 ≤ (2:ℝ)-ε := by
      have : FlagRun.σ ≤ 1 := by norm_num [FlagRun.σ]
      linarith
    refine yp.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ l)))
    exact (Real.rpow_one y).symm.le.trans (Real.rpow_le_rpow_of_exponent_le yo h)
  have scale : ((L*costLog n:ℕ):ℝ) ≤ 41/40*L*y := by
    rw [Nat.cast_mul,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a : ((L*costLog n:ℕ):ℝ)^t ≤ (41/40)^2*Y := by
    refine (Real.rpow_le_rpow (by positivity) scale tp).trans ?_
    rw [Real.mul_rpow (by positivity) yp'.le]
    refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1:ℝ) ≤ 41/40*L) (by norm_num [t,FlagRun.σ] : t ≤ 2))
      (Real.rpow_le_rpow_of_exponent_le yo (by unfold t; linarith : t ≤ 2-ε))
      (by positivity) (by positivity)).trans_eq ?_
    rw [Real.rpow_two]
    unfold Y
    ring
  have h := Nat.ceil_lt_add_one (show 0 ≤ ((L*costLog n:ℕ):ℝ)^t by positivity)
  change 8*((⌈((L*costLog n:ℕ):ℝ)^t⌉₊:ℝ)+1) ≤ 9*L^2*y^((2:ℝ)-ε)
  rw [mul_assoc (9:ℝ)]
  change _ ≤ 9*Y
  linarith only [base,a,h]

def coefficient (L c q : ℕ) : ℝ :=
  32*(L:ℝ) + ((Factors.Common.exponent c:ℝ)+30+q)*(9/8)*(L:ℝ)^2

theorem translate {K q x : ℕ} (big : 2 ≤ n)
    (P : Parameters c (costLog n) (tableZ n ε) L B) (sm : ε < margin C)
    (setup : PrimeCuts.Uniform K C c L n ε)
    (paid : x ≤ 2^(PositionScan.exponent L c (costLog n) (tableZ n ε) +
      2*L*costLog n^2/tableZ n ε + 1 + q*units (L*costLog n))) :
    (x:ℝ) ≤ 2^(coefficient L c q*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have h := slack big P (sm.le.trans ((narrow C).trans
    (show τ ≤ FlagRun.σ by norm_num [τ,FlagRun.σ])))
  have i := setup.exponent_bound
  have r : (1:ℝ) ≤ (Factors.Common.exponent c:ℝ)+30+q := by
    have := Nat.cast_nonneg (α := ℝ) q
    have := Nat.cast_nonneg (α := ℝ) (Factors.Common.exponent c)
    linarith
  have v := mul_le_mul_of_nonneg_left h (le_trans zero_le_one r)
  apply (Nat.cast_le (α := ℝ) |>.mpr paid).trans
  rw [Nat.cast_pow,←Real.rpow_natCast,Nat.cast_ofNat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold PositionScan.exponent coefficient
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith only [r,v,i]

end QIso.Supplement.DigitRequests

end

/-!
## A common receipt at the input order
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.DigitRequests

open CallCost
open AxisPlan
open PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove RootScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {K C n c L H j : ℕ} {ε : ℝ} (big : 2 ≤ n)
    (s : Setup K C c L n ε) (lp : 0 < L)
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (S : List G) (gen : groupOf S = ⊤)
    (O : Deck I) (U : List Y) (T : Stage G)
    (facts : ClassicalFacts.{u,u,u} c)
    (vol : PrimeCuts.volume D ≤ 2^(L*costLog n))
    (distinct : Function.Injective (fun i => (D i).p)) (sol : IsSolvable (start D))
    (tiny : Nat.card (start D) ≤ 2^(j*costLog n^2))
    (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*costLog n)) (bs : T.board.degree ≤ 2^(H*costLog n))
    (group_cost : j+L^2 ≤ envelope K C (tableZ n ε) (costLog n))
    (position_cost : scale L H ≤ envelope K C (tableZ n ε) (costLog n))
set_option maxHeartbeats 3590000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 15200

/-- The outer comparison on a fixed instance. The data need not be
those chosen for the internal shears. -/
def Outer {Z : KernelScan.Output G}
    (i : Instance c (costLog n) (tableZ n ε) L (j+L^2) H Z U T)
    (wide : 256*(PrimeCuts.allowance (j+L^2) (tableZ n ε) + 1)^3 < (j+L^2)*costLog n^2) :
    Prop :=
    let d := costLog n
    let z := tableZ n ε
    let B := j+L^2
    ∀ data : i.Data,
      let o := receipt D A O s.localRoom facts vol distinct sol i data wide
      let L₀ := DigitTrace.actual D A O s.localRoom facts vol distinct sol i data wide
      ResidualScan.Paid T n L B c ε o ∧ L₀.fees.length = o.digits ∧
        L₀.detail.requests ≤ L₀.fees.sum ∧
        L₀.detail.work ≤ 2^(22*units (L*d))*L₀.detail.requests ∧
        L₀.detail.requests ≤ o.digits*2^(2*L*d^2/z+39*units (L*d)) ∧
        L₀.detail.work ≤ o.digits*2^(2*L*d^2/z+61*units (L*d)) ∧
        ((o.terminal + o.digits + L₀.fees.sum + L₀.detail.requests + L₀.detail.work : ℕ):ℝ) ≤
          2^(coefficient L c 112*(Real.logb 2 n)^((2:ℝ)-ε))

include lp distinct sol tiny bs group_cost position_cost big
theorem at_order (sm : ε < margin C) (size : Factors.PrimitiveSize.{u})
    (ready : AxisPlan.Fits K C n ε) :
    let d := costLog n
    let z := tableZ n ε
    let B := j+L^2
    let Z := KernelScan.solve D A S gen O U (2^(H*d)) d z L B s.localRoom
      facts.primitive vol base deg
    ∃ i : Instance c d z L B H Z U T,
      ∃ wide : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2,
        Outer s D A O U T facts vol distinct sol i wide := by
  obtain ⟨i,wide,priced⟩ := AxisPlan.at_order big s lp D A S gen O U T facts vol distinct sol tiny
    base deg bs group_cost position_cost sm size ready
  refine ⟨i,wide,?_⟩
  unfold Outer
  intro d z B data o L₀
  have bound := original D A O s.localRoom facts vol distinct sol i data wide
  have r := requests D A O s.localRoom facts vol distinct sol i data wide
  have old := (i.capped data (selected D A O s.localRoom facts vol distinct sol i wide)
    size facts.primitive).2.2
  have pos := positive i.params
  exact ⟨priced data,L₀.length,L₀.detail.fits,L₀.detail.limit,r.1,r.2,
    DigitRequests.translate big i.params sm s.budget
      (accumulated (x := L₀) bound (pos.trans_le (linear pos)) old)⟩

end QIso.Supplement.DigitRequests

end
