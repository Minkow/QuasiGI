import Supplement.Ree.Field

/-!
# The two nonlinear weights

Every square is a value of the middle weight. The last weight
cannot be additive on a set that contains two independent
prime-field directions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

include S in
theorem outside [Finite K] (a : K) : ∃ b : K, b ≠ 0 ∧ b ≠ a ∧ b ≠ -a := by
  letI := Fintype.ofFinite K
  have l : ({0,a,-a} : Finset K).card < (Finset.univ : Finset K).card := by
    have t := S.size
    rw [Nat.card_eq_fintype_card] at t
    have u := Finset.card_insert_le (0 : K) {a,-a}
    have m := Finset.card_insert_le a {-a}
    rw [Finset.card_singleton] at m
    rw [Finset.card_univ]
    omega
  obtain ⟨b,_,n⟩ := Finset.exists_mem_notMem_of_card_lt_card l
  exact ⟨b,by simpa [not_or] using n⟩

theorem moves [Finite K] : ∃ x : K, S.σ x ≠ x := by
  obtain ⟨x,a,b,c⟩ := outside S 1
  exact ⟨x,fun e => (fixed S e).elim a (fun d => d.elim b c)⟩

theorem high_diff (a b : K) :
    high S (a+b) - high S a - high S b = (a-b)*(a*S.σ b-b*S.σ a) := by
  simp only [high,map_add]
  apply sub_eq_zero.mp
  ring_nf
  simp [three]

theorem one_line {a b : K} (n : b ≠ 0)
    (e : high S (a+b) = high S a + high S b) : a = 0 ∨ a = b ∨ a = -b := by
  have c := high_diff S a b
  rw [e,add_sub_cancel_left,sub_self] at c
  rcases mul_eq_zero.mp c.symm with t|t
  · exact Or.inr (Or.inl (sub_eq_zero.mp t))
  exact relation S n (sub_eq_zero.mp t)

theorem high_not_add [Finite K] : ¬ ∀ a b, high S (a+b) = high S a + high S b := by
  obtain ⟨x,a,b,c⟩ := outside S 1
  intro e
  exact (one_line S one_ne_zero (e x 1)).elim a (fun d => d.elim b c)

theorem weight_square {x : K} (n : x ≠ 0) : ∃ t : Kˣ, middle S t = x^2 := by
  have h := (map_ne_zero_iff S.σ S.σ.injective).mpr n
  refine ⟨Units.mk0 (S.σ x/x) (div_ne_zero h n),?_⟩
  rw [middle,Units.val_mk0,map_div₀,S.twice]
  field_simp

theorem self_neg {t : K} (k : t = -t) : t = 0 := by
  have c : t+t = 0 := by exact eq_neg_iff_add_eq_zero.mp k
  rw [←two_mul,two,neg_one_mul] at c
  exact neg_eq_zero.mp c

end QIso.Supplement.Ree
