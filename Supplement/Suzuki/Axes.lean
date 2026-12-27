import Supplement.Suzuki.Kernel

/-!
# Recovering the axes from the norm

Scalar multiplication is detected by the bracket. A second
difference of the norm on a scalar line recovers the first
coordinate raised to 2 + θ. Removing this term separates the
two other weights even over the smallest field in the family.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Suzuki
open Equiv Perm Subgroup
universe v
variable {K : Type v} [Field K] [CharP K 2]
variable (S : Twist K)

omit [CharP K 2] in
theorem separate (f : Perm (K × K)) {p q : K × K}
    (h : ∀ r, bracket p (f r) = bracket q (f r)) : p = q := by
  apply Prod.ext
  · simpa [bracket] using h (f.symm (0,1))
  · simpa [bracket] using h (f.symm (1,0))

def lead (p : K × K) := p.1^2 * S.σ p.1

theorem difference (p : K × K) (a : K) :
    norm S ((a+1) • p) + norm S (a • p) + norm S p =
      (S.σ a + a^2) * lead S p := by
  simp only [norm,lead,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,map_add,map_one]
  ring_nf
  simp [CharTwo.two_eq_zero]

namespace Scales
variable {S} {f : Perm (K × K)} {c : K} (s : Scales S f c)
include s

theorem scalar (a : K) (p : K × K) : f (a • p) = a • f p := by
  apply separate f
  intro q
  have h (p q : K × K) : bracket (a • p) q = a * bracket p q := by
    simp only [bracket,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [s.form,h,h,s.form,mul_left_comm]

variable [Finite K]

theorem leading (p : K × K) : lead S (f p) = c * lead S p := by
  obtain ⟨a,n⟩ := skew S
  apply mul_left_cancel₀ (mt CharTwo.add_eq_zero.mp n)
  rw [←difference,mul_left_comm _ c,←difference,←s.scalar,←s.scalar,s.size,s.size,s.size]
  ring

theorem cross (p : K × K) : (f p).1*(f p).2 = c * (p.1*p.2) := by
  obtain ⟨a,n⟩ := skew S
  have r (x : K × K) : (f x).1*(f x).2 + S.σ (f x).2 = c * (x.1*x.2 + S.σ x.2) := by
    have h := s.size x
    unfold norm at h
    rw [add_assoc,add_assoc _ (x.1*x.2),mul_add,show (f x).1^2 * _ = _ from s.leading x] at h
    exact add_left_cancel h
  have b := r (a • p)
  rw [s.scalar] at b
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul] at b
  apply mul_left_cancel₀ (sub_ne_zero.mpr n)
  calc
    _ = S.σ a * ((f p).1 * (f p).2 + S.σ (f p).2) -
        (a*(f p).1*(a*(f p).2) + S.σ a*S.σ (f p).2) := by ring
    _ = _ := by rw [r,b]; ring

theorem axes : ∃ a : Kˣ, f (1,0) = (↑a,0) ∧ f (0,1) = (0,wt S a) ∧ c = a * wt S a := by
  obtain ⟨a,b,e⟩ : ∃ a b : K, f (1,0) = (a,b) := ⟨_,_,rfl⟩
  obtain ⟨d,t,j⟩ : ∃ d t : K, f (0,1) = (d,t) := ⟨_,_,rfl⟩
  have x := s.leading (1,0)
  have y := s.leading (0,1)
  simp [e,j,lead] at x y
  have m : a ≠ 0 := by
    intro h
    apply s.nonzero
    rw [←x,h]
    simp
  have z := s.cross (1,0)
  simp [e,m] at z
  subst b d
  have r := s.form (1,0) (0,1)
  simp [bracket,e,j] at r
  have u : c = a * wt S a := by rw [←x,wt]; ring
  refine ⟨Units.mk0 a m,e,?_,u⟩
  rw [j,Units.val_mk0,mul_left_cancel₀ m (r.trans u)]

theorem rigid : ∃ a : Kˣ, ∀ p, f p = stretch S a p := by
  obtain ⟨a,x,y,b⟩ := s.axes
  refine ⟨a,fun p => ?_⟩
  have u := s.form p (1,0)
  have v := s.form p (0,1)
  simp [x,y,b,bracket] at u v
  apply Prod.ext
  · apply mul_right_cancel₀ (mt (wt_eq_zero S).mp a.ne_zero)
    rw [v]
    simp only [stretch]
    ring
  apply mul_right_cancel₀ a.ne_zero
  rw [u]
  simp only [stretch]
  ring

end Scales

end QIso.Supplement.Suzuki
