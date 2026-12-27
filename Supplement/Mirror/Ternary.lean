import Supplement.Mirror.Five

/-!
# A ternary orthogonal basis in dimension three

Split off a hyperbolic plane. The remaining line has nonzero
polar length. Pairing it with the equal-length direction in the
plane changes both lengths to the opposite sign.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

theorem three_zero (r : Nat.card K = 3) : (3 : K) = 0 := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite K
  have k := Nat.cast_card_eq_zero K
  rwa [←Nat.card_eq_fintype_card,r,Nat.cast_ofNat] at k

theorem rank_one [Finite V] (O : Model K V) (d : finrank K V = 1) :
    ∃ x, O.B x x ≠ 0 := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,p⟩ := exists_ne (0 : V)
  refine ⟨x,fun t => p (O.B.reg _ (fun y => ?_))⟩
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' x p).mp d y
  rw [O.B.scale,t,mul_zero]

theorem ternary_axes (n : O.B w w ≠ 0)
    (u : O.B x x = O.B w w) (v : O.B y y = -O.B w w)
    (r : O.B x y = 0) (s : O.B x w = 0) (t : O.B y w = 0) (k : (3 : K) = 0) :
    ∃ z : Fin 3 → V, Axes O.B z (-O.B w w) := by
  let z : Fin 3 → V := ![x+w,x-w,y]
  have g : O.B w w + O.B w w = -O.B w w := by linear_combination O.B w w * k
  have l : O.B (x+w) (x-w) = 0 := by
    rw [O.B.add_left,O.B.sub_right,O.B.sub_right,u,s,O.B.flip_zero s]
    abel
  have b : O.B (x+w) y = 0 := by rw [O.B.add_left,r,O.B.flip_zero t,zero_add]
  have c : O.B (x-w) y = 0 := by rw [O.B.sub_left,r,O.B.flip_zero t,sub_zero]
  refine ⟨z,neg_ne_zero.mpr n,?_,?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · change O.B (x+w) (x+w) = _
      rw [O.B.add_left,O.B.add,O.B.add,u,s,O.B.flip_zero s,add_zero,zero_add,g]
    · change O.B (x-w) (x-w) = _
      rw [O.B.sub_left,O.B.sub_right,O.B.sub_right,u,s,O.B.flip_zero s,
        sub_zero,zero_sub,sub_neg_eq_add,g]
    exact v
  intro i j e
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact l
    exact b
  · rcases (show j = 0 ∨ j = 2 by omega) with rfl|rfl
    · exact O.B.flip_zero l
    exact c
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact O.B.flip_zero b
  exact O.B.flip_zero c

variable [Finite V] [Finite K]

theorem equal_lengths (O : Model K V) (d : finrank K V = 3)
    (r : Nat.card K = 3) (p : ∀ a, O.s.σ a = a) :
    -O.s.η = 1 ∧ ∃ a, ∃ z : Fin 3 → V, Axes O.B z a := by
  obtain ⟨P⟩ := PolarIndex.pair O d.ge
  obtain ⟨z,n⟩ := rank_one P.residual (by have := P.rank; omega)
  let a := O.B z.val z.val
  change a ≠ 0 at n
  have m : -O.s.η = 1 := by
    have k := O.B.swap z.val z.val
    rw [O.sign,O.twist,p] at k
    exact mul_right_cancel₀ n (k.symm.trans (one_mul a).symm)
  have q := three_zero r
  have l : a+a = -a := by linear_combination a*q
  have j : O.B (P.u - a • P.v) (P.u - a • P.v) = a := by
    rw [O.B.sub_left,O.B.scale_left,O.B.sub_right,O.B.sub_right,O.B.scale,O.B.scale,
      P.uu,P.vv,P.uv,P.vu,m,O.twist,p]
    linear_combination -a*q
  have y : O.B (P.u + a • P.v) (P.u + a • P.v) = -a := by
    rw [O.B.add_left,O.B.scale_left,O.B.add,O.B.add,O.B.scale,O.B.scale,
      P.uu,P.vv,P.uv,P.vu,m,O.twist,p]
    exact (by ring : (0+a*1)+a*(1+a*0) = a+a).trans l
  have e : O.B (P.u - a • P.v) (P.u + a • P.v) = 0 := by
    rw [O.B.sub_left,O.B.scale_left,O.B.add,O.B.add,O.B.scale,O.B.scale,
      P.uu,P.vv,P.uv,P.vu,m,O.twist,p]
    ring
  exact ⟨m,-a,ternary_axes (O := O) (w := z.val) n j y e
    (by rw [O.B.sub_left,O.B.scale_left,left,right,mul_zero,sub_zero])
    (by rw [O.B.add_left,O.B.scale_left,left,right,mul_zero,zero_add]) q⟩

end QIso.Supplement.Mirror
