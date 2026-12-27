import Supplement.MinusSix.Quadratic

/-!
# Two coordinates on the anisotropic plane

Choose the second vector with a prescribed mixed pairing,
avoiding the first vector. Anisotropy then decides its length
over both small fields.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.MinusSix
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w z u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

def Small (K : Type v) [Field K] := Nat.card K = 2 ∨ Nat.card K = 3

theorem two_zero (p : Nat.card K = 2) : (2 : K) = 0 := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite K
  have k := Nat.cast_card_eq_zero K
  rwa [←Nat.card_eq_fintype_card,p,Nat.cast_ofNat] at k

theorem Small.prime (p : Small K) : (Nat.card K).Prime := by
  rcases p with h|h <;> rw [h] <;> decide

theorem Small.six (p : Small K) : (6 : K) = 0 := by
  rw [show (6 : K) = 2*3 by norm_num]
  rcases p with q|q
  · rw [two_zero q,zero_mul]
  rw [Mirror.three_zero q,mul_zero]

theorem Small.five (p : Small K) : (5 : K) ≠ 0 := by
  have h : (5 : K) = -1 := by linear_combination p.six
  rw [h]
  exact neg_ne_zero.mpr one_ne_zero

theorem choose_second [Finite V] (r : Ordinary O) (d : finrank K V = 2)
    (n : x ≠ 0) (a : K) : ∃ y, y ≠ x ∧ O.B x y = a := by
  obtain ⟨u,m⟩ := O.unit n
  have t : O.B x (a • u) = a := by rw [O.B.scale,r.swap u,m,mul_one]
  by_cases e : a • u = x
  · let f := O.B.right x
    haveI : Nontrivial (LinearMap.ker f) := finrank_pos_iff.mp (by
      have y := f.finrank_range_add_finrank_ker
      have k := (LinearMap.range f).finrank_le
      rw [finrank_self] at k
      omega : 0 < finrank K (LinearMap.ker f))
    obtain ⟨z,b⟩ := exists_ne (0 : LinearMap.ker f)
    have p : O.B x z.val = 0 := LinearMap.mem_ker.mp z.property
    refine ⟨a • u + z.val,?_,by rw [O.B.add,t,p,add_zero]⟩
    rw [e]
    exact fun h => b (Subtype.ext (add_eq_left.mp h))
  exact ⟨_,e,t⟩

theorem length [Finite K] (r : Ordinary O) (s : Small K)
    (u : ∀ w, w ≠ 0 → Q O w ≠ 0)
    (n : Q O x ≠ 0) (m : y ≠ x) (k : O.B x y = -Q O x) :
    Q O y = -Q O x := by
  have z : y ≠ 0 := by
    intro e
    rw [e,O.B.zero_right] at k
    exact (neg_ne_zero.mpr n) k.symm
  have l := u y z
  rcases s with q|q
  · rw [binary_one q n,binary_one q l,eq_neg_iff_add_eq_zero,one_add_one_eq_two,two_zero q]
  letI := Fintype.ofFinite K
  have j := FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero l n)
  rw [←Nat.card_eq_fintype_card,q,show 3-1 = 2 from rfl,sq_eq_one_iff] at j
  rcases j with v|v
  · have p := u (x-y) (sub_ne_zero.mpr m.symm)
    apply (p ?_).elim
    rw [r.sub,k,(div_eq_one_iff_eq n).mp v]
    linear_combination Q O x * Mirror.three_zero q
  rw [div_eq_iff n] at v
  rw [v,neg_one_mul]

theorem anisotropic [Finite V] [Finite K] (r : Ordinary O) (s : Small K)
    (d : finrank K V = 2) (u : ∀ w, w ≠ 0 → Q O w ≠ 0) :
    ∃ x y, Q O x ≠ 0 ∧ Q O y = -Q O x ∧ O.B x y = -Q O x := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  obtain ⟨y,k,l⟩ := choose_second r d n (-Q O x)
  exact ⟨x,y,u x n,length r s u (u x n) k l,l⟩

end QIso.Supplement.MinusSix
