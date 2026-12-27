import Mathlib.Analysis.Complex.ExponentialBounds
import Supplement.CentralLift
import Quasigroup.SocleAut

/-!
# Dimension estimates for the fourth-power threshold

For abelian sections the scalar field has at least three elements.
We use the tangent inequality for the exponential to avoid a
case analysis on small group orders. All cutoffs are inclusive.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Index
open Real
variable {a b d k q t r : ℕ}

private theorem log_three_lower : (109:ℝ)/100 ≤ log 3 := by
  have h := log_le_log (by positivity) (show (2:ℝ)^19 ≤ 3^12 by norm_num)
  rw [log_pow,log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

/-- Apply exp(z-1) ≥ z with z = (log t + (log 2)/2)/4. -/
private theorem tangent (x : ℝ) (p : 1 ≤ x) :
    (log x + log 2 / 2)^2 ≤ (7/2) * √x * log 3 * log 2 := by
  let y := log x + log 2 / 2
  have hp : 0 < x := by linarith
  have hy : 0 ≤ y := by unfold y; linarith [log_two_gt_d9, log_nonneg p]
  have e : 0 < exp 1 := exp_pos _
  have b := add_one_le_exp (y/4 - 1)
  rw [exp_sub,le_div_iff₀ e] at b
  have le : y * exp 1 ≤ 4 * exp (y/4) := by linarith
  have s := pow_le_pow_left₀ (mul_nonneg hy e.le) le 2
  rw [mul_pow,mul_pow,sq (exp (y/4)),←exp_add] at s
  have w : exp (y/4 + y/4) = √x * √(√2) := by
    rw [show y/4+y/4 = log x / 2 + log 2 / 2 / 2 from by unfold y; ring,
      exp_add,exp_half,exp_half,exp_half,exp_log hp,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [w] at s
  have rt : √(√2) ≤ 6/5 := sqrt_le_iff.mpr ⟨by norm_num,sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩⟩
  have ct : 16 * (6/5:ℝ) ≤ 7/2 * log 3 * log 2 * exp 1 ^ 2 := by
    have hh : 271/100 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have hh' : (69:ℝ)/100 ≤ log 2 := by linarith [log_two_gt_d9]
    calc
      _ ≤ (7/2:ℝ) * (109/100) * (69/100) * (271/100)^2 := by norm_num
      _ ≤ _ := by gcongr; exact log_three_lower
  change y ^ 2 ≤ _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos e)
  exact s.trans ((le_of_eq (by ring : (4:ℝ)^2 * (√x * √(√2)) =
    (16 * √(√2)) * √x)).trans ((mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left rt (by norm_num : (0:ℝ) ≤ 16)).trans ct)
    (sqrt_nonneg x)).trans_eq (by ring)))

theorem generator_log (p : 0 < t) (field : 3 ≤ q) :
    (↑(Nat.log 2 t + 1) : ℝ) * log t ≤ (7/2) * √t * log q := by
  have l : 1 ≤ (t:ℝ) := by exact_mod_cast p
  have z : (0:ℝ) < log 2 := by linarith [log_two_gt_d9]
  have m : (2:ℝ)^(Nat.log 2 t) ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 p.ne'
  have b := log_le_log (by positivity) m
  rw [log_pow] at b
  have h := log_le_log (by norm_num) (show (3:ℝ) ≤ q by exact_mod_cast field)
  have s := tangent t l
  push_cast
  apply le_of_mul_le_mul_right _ z
  calc
    _ ≤ (log t + log 2 / 2)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right b (log_nonneg l),sq_nonneg (log 2)]
    _ ≤ _ := s.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) z.le)

private theorem room (hd : 4 ≤ d) (big : d < a) (cap : a*b ≤ d^2) (lo : 1 ≤ b)
    (h : t ≤ a) : (7/2) * √(t:ℝ) + b + 1 ≤ 4 * d := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have d4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have da : (d:ℝ) ≤ a := by exact_mod_cast big.le
  have hcap : (a:ℝ)*b ≤ (d:ℝ)^2 := by exact_mod_cast cap
  have sa : √(a:ℝ) ≤ d := sqrt_le_iff.mpr ⟨by positivity,by
    exact_mod_cast (Nat.le_mul_of_pos_right a lo).trans cap⟩
  have z : (b:ℝ)-1 ≤ 2*((d:ℝ) - √(a:ℝ)) := by
    apply le_of_mul_le_mul_left _ ap
    nlinarith only [hcap,sq_sqrt ap.le,mul_le_mul_of_nonneg_right
      (show (d:ℝ)+√(a:ℝ) ≤ 2*a by linarith) (sub_nonneg.mpr sa)]
  have le := sqrt_le_sqrt (show (t:ℝ) ≤ a by exact_mod_cast h)
  linarith only [d4,sa,z,le]

theorem log_large (p : 0 < t) (h : t ≤ a) (field : 3 ≤ q) (hd : 4 ≤ d)
    (big : d < a) (cap : a*b ≤ d^2) (lo : 1 ≤ b) :
    q * (t^(Nat.log 2 t+1) * q^b) ≤ q^(4*d) := by
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have tpos : 0 < (t:ℝ) := by exact_mod_cast p
  have pay := mul_le_mul_of_nonneg_right (room hd big cap lo h)
    (log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast (by omega : 1 ≤ q)))
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  have u := generator_log p field
  push_cast at u ⊢
  linarith only [pay,u]

/-- For an order below eight, images of at most two generators suffice.
For larger orders the square-root estimate already has slack. -/
theorem log_small (p : 0 < t) (width : t ≤ a) (field : 3 ≤ q) :
    (t^(Nat.log 2 t + 1))^2 ≤ q^(3*a) := by
  by_cases hi : 8 ≤ t
  · have qpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
    have tpos : 0 < (t:ℝ) := by exact_mod_cast p
    have m : 8 ≤ (t:ℝ) := by exact_mod_cast hi
    have r : 7 * √(t:ℝ) ≤ 3 * t := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith [sq_sqrt tpos.le]
    have b := mul_le_mul_of_nonneg_right (r.trans (mul_le_mul_of_nonneg_left
      (show (t:ℝ) ≤ a by exact_mod_cast width) (by norm_num)))
      (log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast (by omega : 1 ≤ q)))
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,log_pow]
    have u := generator_log p field
    push_cast at u ⊢
    linarith only [b,u]
  have r : Nat.log 2 t < 3 := Nat.log_lt_of_lt_pow p.ne' (by omega)
  have sqr (x : ℕ) (p : 1 ≤ x) : x^2 ≤ 3^x := by
    induction x,p using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      by_cases e : x = 1
      · subst x; decide
      rw [pow_succ 3]
      nlinarith [show 2 ≤ x by omega]
  rw [←pow_mul,mul_comm,pow_mul,mul_comm 3,pow_mul]
  exact (Nat.pow_le_pow_left (sqr t p) _).trans
    ((Nat.pow_le_pow_right (by positivity) (show Nat.log 2 t + 1 ≤ 3 by omega)).trans
      (Nat.pow_le_pow_left ((Nat.pow_le_pow_left field t).trans
        (Nat.pow_le_pow_right (by omega) width)) _))

/-- Each nonscalar commuting block used in this bound is noncommutative.
Thus its algebra has dimension at least three. -/
private theorem scale_prod (lo : 3 ≤ a) (pos : 1 ≤ k) : k*(k-1+a) ≤ a^k := by
  induction k, pos using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ,Nat.succ_sub_one]
    rw [show k-1+a = k+a-1 by omega] at ih
    have m : k * (k+a) ≤ a^k + k := by
      have h := Nat.sub_add_cancel (show 1 ≤ k+a by omega)
      nlinarith [congrArg (k*·) h]
    have t : k + a ≤ a^k + 1 := by
      have h : k+a-1 ≤ k*(k+a-1) := Nat.le_mul_of_pos_left _ hk
      omega
    have l : k + 1 ≤ a^k := by omega
    nlinarith [Nat.mul_le_mul_right (a^k) lo]

theorem destinations (pos : 1 ≤ k) : k ≤ 2^(k-1) := by
  have h := Nat.lt_two_pow_self (n := k-1)
  omega

theorem square_product (two : 2 ≤ k) : (k*(k+2))^2 < 9*3^k := by
  by_cases e : k = 2
  · subst k; decide
  have three : 3 ≤ k := by omega
  clear two e
  induction k,three using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have b : 3*((k+1)*(k+1+2)) ≤ 5*(k*(k+2)) := by nlinarith
    rw [pow_succ 3]
    nlinarith only [ih,Nat.pow_le_pow_left b 2, Nat.zero_le ((k*(k+2))^2)]

theorem component_code (qlo : 2 ≤ q) (pos : 1 ≤ k) :
    (k * q^a)^k ≤ q^(k*(k-1+a)) := by
  have h := (destinations pos).trans (Nat.pow_le_pow_left qlo _)
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right (q^a) h) k).trans ?_
  rw [← pow_add, ← pow_mul, Nat.mul_comm]

theorem many_small (qlo : 2 ≤ q) (lo : 3 ≤ a) (pos : 1 ≤ k) (cap : a^k ≤ b) :
    ((k * q^a)^k)^2 ≤ q^(3*b) := by
  have h := (scale_prod lo pos).trans cap
  apply (Nat.pow_le_pow_left (component_code qlo pos) 2).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem many_large (qlo : 2 ≤ q) (lo : 3 ≤ a) (two : 2 ≤ k) (cap : a^k ≤ d^2) :
    (k * q^a)^k ≤ q^(3*d) := by
  have r : 3*(k-1+a) ≤ (k+2)*a := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have b : 3*(k*(k-1+a)) ≤ k*(k+2)*a := by
    rw [mul_assoc k,mul_left_comm]
    exact Nat.mul_le_mul_left _ r
  have x : 3^k * a^2 ≤ 9*d^2 := by
    have e : 3^k = 9*3^(k-2) := by
      rw [←show (3:ℕ)^2 = 9 by decide,←pow_add,Nat.add_sub_cancel' two]
    rw [e,mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right (a^2) (Nat.pow_le_pow_left lo (k-2))).trans
    rwa [←pow_add,Nat.sub_add_cancel two]
  have z := Nat.mul_lt_mul_of_pos_right (square_product two) (show 0 < a^2 by positivity)
  have h : k*(k-1+a) < 3*d := by nlinarith only [Nat.pow_le_pow_left b 2,x,z]
  exact (component_code qlo (by omega : 1 ≤ k)).trans (Nat.pow_le_pow_right (by omega) h.le)

/-- For 2 ≤ a ≤ d, d ≥ 4, the ratio (log a)/a is at least (log d)/d.
At a = 2 this follows from d² ≤ 2^d. -/
private theorem slope (hd : 4 ≤ d) (h : 2 ≤ a) (e : a ≤ d) :
    (a:ℝ) * log d ≤ (d:ℝ) * log a := by
  have dpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have apos : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  by_cases t : a = 2
  · subst a
    have b : d^2 ≤ 2^d := by
      clear e dpos
      induction d,hd using Nat.le_induction with
      | base => decide
      | succ d hd ih => rw [pow_succ 2]; nlinarith
    have f := log_le_log (by positivity) (show (d:ℝ)^2 ≤ 2^d by exact_mod_cast b)
    rw [log_pow,log_pow] at f
    simpa only [Nat.cast_ofNat] using f
  have r := log_le_sub_one_of_pos (div_pos dpos apos)
  rw [log_div dpos.ne' apos.ne'] at r
  have z := mul_le_mul_of_nonneg_right r apos.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ apos.ne',one_mul] at z
  have l : 1 ≤ log a := by
    have := log_le_log (by norm_num) (show (3:ℝ) ≤ a by exact_mod_cast (by omega : 3 ≤ a))
    linarith [log_three_lower]
  nlinarith [show (a:ℝ) ≤ d by exact_mod_cast e]

theorem total {l : List ℕ} (hd : 4 ≤ d) (h : ∀ x ∈ l, 2 ≤ x ∧ x ≤ d)
    (prod : l.prod ≤ d^2) : l.sum ≤ 2*d := by
  have b : 0 < l.prod ∧ (l.sum:ℝ) * log d ≤ (d:ℝ) * log l.prod := by
    clear prod
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨lo,hi⟩ := h a (List.mem_cons_self ..)
      obtain ⟨p,b⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have t := slope hd lo hi
      have ap : 0 < a := by omega
      rw [List.prod_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
        log_mul (by positivity) (by positivity)]
      exact ⟨Nat.mul_pos ap p,by linarith⟩
  have z : (0:ℝ) < log d := log_pos (by exact_mod_cast (by omega : 1 < d))
  have v := log_le_log (Nat.cast_pos.mpr b.1) (show (l.prod:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast prod)
  rw [log_pow] at v
  rw [Nat.cast_ofNat] at v
  have m := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) d)
  exact_mod_cast (show (l.sum:ℝ) ≤ 2*d by
    apply le_of_mul_le_mul_right _ z
    linarith only [m,b.2])

end QIso.Supplement.Index
