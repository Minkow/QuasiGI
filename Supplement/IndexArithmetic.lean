import Supplement.CentralLift
import Quasigroup.SocleAut

/-!
# Uniform integer bounds for the small-index reduction

Here a denotes a dimension of a matrix algebra over its central field,
not a natural-module dimension. The product of the algebra dimensions
does not exceed d². No logarithm of a real variable is needed.
-/
set_option autoImplicit false
namespace QIso.Supplement.Index
variable {a b d k q t r : ℕ}

/-! An abelian section of order t costs at most one character
and the images of floor(log₂ t) generators. -/

theorem short_square (r : ℕ) : (r+1)^2 ≤ 2*2^r + 1 := by
  induction r with
  | zero => norm_num
  | succ r h =>
    rw [pow_succ 2]
    rcases r with _|_|r
    · norm_num
    · norm_num
    nlinarith only [h, Nat.zero_le (r^2), Nat.zero_le r]

/-- The square estimate may lose one bit. At the lower endpoint
of a dyadic interval the actual exponent is r(r+1). -/
theorem log_small (tpos : 0 < t) (width : t ≤ a) (field : 2 ≤ q) :
    t^(Nat.log 2 t + 1) ≤ q^(2*a) := by
  let r := Nat.log 2 t
  have h : 2^r ≤ t := Nat.pow_log_le_self _ tpos.ne'
  apply le_trans _ (Nat.pow_le_pow_left field (2*a))
  rcases h.eq_or_lt with e|lt
  · calc
      _ = (2^r)^(r+1) := congrArg (· ^ (r+1)) e.symm
      _ ≤ _ := by
        rw [←pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [short_square r]
  have m : t ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  apply (Nat.pow_le_pow_left m (r+1)).trans
  rw [←pow_mul,←sq]
  apply Nat.pow_le_pow_right (by decide)
  have := short_square r
  omega

theorem long_square (h : 7 ≤ r) : ((r+1)^2 + 1)^2 ≤ 36*2^r := by
  induction r,h using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    have s : 3*((r+1+1)^2+1) ≤ 4*((r+1)^2+1) := by nlinarith
    rw [pow_succ 2]
    nlinarith [Nat.pow_le_pow_left s 2]

theorem log_large (tpos : 0 < t) (cap : t ≤ d^2) (field : 2 ≤ q) (dim : 7 ≤ d) :
    t^(Nat.log 2 t + 1) ≤ q^(6*d-1) := by
  let r := Nat.log 2 t
  have h : 2^r ≤ d^2 := (Nat.pow_log_le_self _ tpos.ne').trans cap
  apply le_trans _ (Nat.pow_le_pow_left field (6*d-1))
  have m : t ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  by_cases edge : r = 6 ∧ d ≤ 8
  · have ht : t ≤ 2^6 := cap.trans ((Nat.pow_le_pow_left edge.2 2).trans (by decide))
    have hd : 8 ≤ d := by
      rw [edge.1] at h
      nlinarith
    apply (Nat.pow_le_pow_left ht (r+1)).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.pow_le_pow_left m (r+1)).trans
  rw [←pow_mul,←sq]
  apply Nat.pow_le_pow_right (by decide)
  by_cases hi : 7 ≤ r
  · have b := (long_square hi).trans (Nat.mul_le_mul_left _ h)
    have z : (r+1)^2 + 1 ≤ 6*d := by nlinarith
    omega
  by_cases tail : r = 6
  · rw [tail]; omega
  have b := Nat.pow_le_pow_left (by omega : r+1 ≤ 6) 2
  omega

theorem scale_prod (ha : 2 ≤ a) (hk : 1 ≤ k) : k*a ≤ a^k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ,add_mul,one_mul]
    nlinarith [Nat.mul_le_mul_left (a^k) ha]

/-! A nonabelian section with k factors uses one destination
and one algebra element for each factor. -/

theorem destinations (pos : 1 ≤ k) : k ≤ 2^(k-1) := by
  have h := Nat.lt_two_pow_self (n := k-1)
  omega

theorem swaps (pos : 1 ≤ k) : k*(k-1) ≤ 2^k := by
  by_cases few : k ≤ 2
  · exact (Nat.mul_le_mul few (by omega : k-1 ≤ 1)).trans
      (Nat.pow_le_pow_right (n := 2) (by decide) pos)
  have three : 3 ≤ k := by omega
  clear pos few
  induction k,three using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ, Nat.succ_sub_one]
    nlinarith [congrArg (k*·) (Nat.sub_add_cancel (show 1 ≤ k by omega))]

theorem square_product (two : 2 ≤ k) : (k*(k+1))^2 < 36*2^k := by
  by_cases few : k ≤ 4
  · have lo : 4*(k-1) ≤ 2^k := by
      have h := Nat.lt_two_pow_self (n := k-2)
      rw [show k = 2+(k-2) by omega]
      rw [pow_add]
      norm_num
      omega
    have a := Nat.pow_le_pow_left (show k*(k+1) ≤ k*5 from Nat.mul_le_mul_left _ (by omega)) 2
    nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have five : 5 ≤ k := by omega
  clear few two
  induction k,five using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have r : 5*((k+1)*(k+1+1)) ≤ 7*(k*(k+1)) := by nlinarith
    rw [pow_succ 2]
    nlinarith [Nat.pow_le_pow_left r 2]

theorem component_code (qlo : 2 ≤ q) (pos : 1 ≤ k) :
    (k * q^a)^k ≤ q^(k*(k-1+a)) := by
  have h := (destinations pos).trans (Nat.pow_le_pow_left qlo _)
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right (q^a) h) k).trans ?_
  rw [← pow_add, ← pow_mul, Nat.mul_comm]

theorem many_small (qlo : 2 ≤ q) (lo : 2 ≤ a) (pos : 1 ≤ k) (cap : a^k ≤ b) :
    (k * q^a)^k ≤ q^(2*b) := by
  have h := (swaps pos).trans ((Nat.pow_le_pow_left lo _).trans cap)
  have g := (scale_prod lo pos).trans cap
  apply (component_code qlo pos (a := a)).trans
  apply Nat.pow_le_pow_right (by omega)
  rw [mul_add]
  omega

theorem many_large (qlo : 2 ≤ q) (lo : 2 ≤ a) (two : 2 ≤ k) (cap : a^k ≤ d^2) :
    (k * q^a)^k ≤ q^(6*d-1) := by
  have r : 2*(k-1+a) ≤ (k+1)*a := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have b : 2*(k*(k-1+a)) ≤ k*(k+1)*a := by
    rw [mul_assoc k,mul_left_comm]
    exact Nat.mul_le_mul_left _ r
  have x : 2^k * a^2 ≤ 4*d^2 := by
    have e : 2^k = 4*2^(k-2) := by
      rw [←show (2:ℕ)^2 = 4 by decide,←pow_add,Nat.add_sub_cancel' two]
    rw [e,mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right (a^2) (Nat.pow_le_pow_left lo (k-2))).trans
    rwa [←pow_add,Nat.sub_add_cancel two]
  have z := Nat.mul_lt_mul_of_pos_right (square_product two) (show 0 < a^2 by positivity)
  have h : k*(k-1+a) < 6*d := by
    nlinarith only [Nat.pow_le_pow_left b 2,x,z]
  exact (component_code qlo (by omega : 1 ≤ k)).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem sum_prod {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have t : ∀ y ∈ l, 2 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have z := ih t
    rw [List.sum_cons,List.prod_cons]
    rcases l with _|⟨y,l⟩
    · simp
    have hy := t y (List.mem_cons_self ..)
    have b : 2 ≤ (y::l).sum := by rw [List.sum_cons]; omega
    nlinarith

private theorem running {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x ∧ x ≤ d)
    (lo : 1 ≤ b) (hi : b ≤ d) (all : b*l.prod ≤ d^2) :
    l.sum + (if b = 1 then 0 else b) ≤ 3*d := by
  induction l generalizing b with
  | nil => simp; split <;> omega
  | cons x l ih =>
    obtain ⟨hx,xd⟩ := h x (List.mem_cons_self ..)
    have t : ∀ y ∈ l, 2 ≤ y ∧ y ≤ d := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons,←mul_assoc] at all
    rw [List.sum_cons]
    by_cases e : b*x ≤ d
    · have a : 2 ≤ b*x := by nlinarith
      have w := ih t (by omega : 1 ≤ b*x) e all
      rw [if_neg (show b*x ≠ 1 by omega)] at w
      split
      · subst b; omega
      have : 2 ≤ b := by omega
      nlinarith
    have p : l.prod ≤ d := by
      by_contra! u
      exact all.not_gt (by nlinarith)
    have s := sum_prod (l := l) (fun y hy => (t y hy).1)
    split <;> omega

theorem total {l : List ℕ} (pos : 0 < d) (h : ∀ x ∈ l, 2 ≤ x ∧ x ≤ d)
    (prod : l.prod ≤ d^2) : l.sum ≤ 3*d := by
  simpa using running h le_rfl pos (by simpa using prod : 1*l.prod ≤ d^2)

end QIso.Supplement.Index
