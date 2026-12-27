import Supplement.JointWeight.Degree

/-!
# Paying for all three terms at once

Retain the whole alternating group for fewer than ten letters.
For a longer factor use disjoint five-letter blocks. One block
pays for eleven bits, including the permutation and outer costs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.JointWeight
open Factors Diagonal Overlap Subgroup Equiv Finset Primitive
universe u

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

def charge (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] : ℝ :=
  factorWeight T + xi (Out T) + 4

theorem five_letters : 11 ≤ 5 * lg 5 := by
  have h := floor_bits (k := 11) (n := 5^5) (by decide)
  rw [lg_pow] at h
  norm_num at h
  exact h

theorem four_pow {q : ℕ} (lo : 2 ≤ q) : 7*q ≤ 4^q := by
  induction q,lo using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [pow_succ]
    omega

theorem long {l : ℕ} (h : 10 ≤ l) :
    (l:ℝ) + lg l + 4 ≤ 5 * ((l/5 : ℕ):ℝ) * lg 5 := by
  have one : 2 ≤ l/5 := by omega
  have n : l ≤ 7 * (l/5) := by omega
  have t := monotone (by omega : 0 < l) (n.trans (four_pow one))
  rw [lg_pow,show lg 4 = 2 by
    rw [show 4 = 2^2 by decide,lg_pow,show lg 2 = 1 by simp [lg]]; norm_num] at t
  have b : (l:ℝ) ≤ 7 * ((l/5 : ℕ):ℝ) := by exact_mod_cast n
  have p : (2:ℝ) ≤ ((l/5 : ℕ):ℝ) := by exact_mod_cast one
  have m := mul_le_mul_of_nonneg_left five_letters (Nat.cast_nonneg (α := ℝ) (l/5))
  linarith

theorem short {l : ℕ} (lo : 5 ≤ l) (h : l < 10) :
    (l:ℝ) ≤ 4 * lg l ∧ (l:ℝ) + 4 ≤ 5 * lg l := by
  by_cases e : l < 8
  · have w := monotone (by decide) lo
    have le : (l:ℝ) ≤ 7 := by exact_mod_cast (by omega : l ≤ 7)
    constructor <;> linarith [five_letters]
  have w : 3 ≤ lg l := by simpa using floor_bits (k := 3) (n := l) (by omega)
  have le : (l:ℝ) ≤ 9 := by exact_mod_cast (by omega : l ≤ 9)
  constructor <;> linarith

theorem keep (na : Nonabelian T) (w : factorWeight T ≤ 4 * lg (leastIndex T))
    (h : charge T ≤ 5 * lg (leastIndex T)) :
    ∃ R : Replacement T, charge T ≤ 5 * ∑ _ : Fin R.count, lg (leastIndex R.B) := by
  refine ⟨{
    count := 1, B := T, nonab := na
    embed := Pi.evalMonoidHom (fun _ : Fin 1 => T) 0, faithful := ?_, cost := ?_},?_⟩
  · intro x y e
    funext i
    rw [Subsingleton.elim i 0]
    exact e
  · simpa only [sum_const,card_univ,Fintype.card_fin,one_smul] using w
  · change charge T ≤ 5 * ∑ _ : Fin 1, lg (leastIndex T)
    simpa only [sum_const,card_univ,Fintype.card_fin,one_smul] using h

theorem block (h : OuterMass.{u}) (na : Nonabelian T) :
    ∃ R : Replacement T, charge T ≤ 5 * ∑ _ : Fin R.count, lg (leastIndex R.B) := by
  have x := h T na
  by_cases alt : ∃ l, Alternating T l
  · obtain ⟨l,a⟩ := alt
    rw [alternating_degree a] at x
    by_cases lo : l < 10
    · apply keep na
      · rw [factor_alt na a,alternating_degree a]
        exact (short a.1 lo).1
      have o := small_outer h na (by rwa [alternating_degree a])
      rw [charge,factor_alt na a,alternating_degree a,o,add_zero]
      exact (short a.1 lo).2
    obtain ⟨⟨f,hf⟩,bound⟩ := alternating_replacement na a
    let B := ULift.{u} (Alt 5)
    let e : B ≃* Alt 5 := MulEquiv.ulift
    letI : IsSimpleGroup B := e.isSimpleGroup
    let φ : (Fin (l/5) → B) →* (Fin (l/5) → Alt 5) := {
      toFun v i := e (v i)
      map_one' := funext fun _ => map_one e
      map_mul' _ _ := funext fun _ => map_mul e _ _ }
    have hi : Function.Injective φ := fun _ _ eq => funext fun i => e.injective (congrFun eq i)
    have c : factorWeight T ≤ 4 * ∑ _ : Fin (l/5), Real.logb 2 (leastIndex B) := by
      rwa [leastIndex_iso e]
    have hn : Nonabelian B := by
      obtain ⟨x,y,ne⟩ := five_nonabelian
      exact ⟨e.symm x,e.symm y,fun he => ne (e.symm.injective (by rw [map_mul,map_mul,he]))⟩
    refine ⟨{
      count := l/5, B := B, nonab := hn
      embed := f.comp φ, faithful := hf.comp hi, cost := c },?_⟩
    change _ ≤ 5 * ∑ _ : Fin (l/5), lg (leastIndex B)
    rw [charge,leastIndex_iso e,five_index,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←mul_assoc,factor_alt na a]
    exact (add_le_add_right (add_le_add_left x _) _).trans (long (by omega))
  have k : factorWeight T = lg (leastIndex T) := by
    rw [factorWeight,if_pos na,degreeCost,dif_neg alt]
    rfl
  have m := (monotone (by decide) (least_five na))
  apply keep na
  · rw [k]
    linarith [five_letters]
  rw [charge,k]
  linarith [five_letters]

end QIso.Supplement.JointWeight
