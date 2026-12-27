import Supplement.Pivot.Assemble
import Supplement.RankTwo.Fourth

/-!
# A quarter turn in a symplectic four-space
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Pivot
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y w u v' : V} {t d c : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

open Trim FullDegree
variable {C : Chart O 2}

theorem exhaust (C : Chart O 2) (d : finrank K V = 4) {U : Submodule K V}
    (x : E C 0 ∈ U) (y : F C 0 ∈ U) (w : E C 1 ∈ U) (v : F C 1 ∈ U) :
    ∀ u, u ∈ U := by
  apply all_mem C
  · intro i
    by_cases e : i = 0
    · rwa [e]
    rw [show i = 1 by omega]
    exact w
  · intro i
    by_cases e : i = 0
    · rwa [e]
    rw [show i = 1 by omega]
    exact v
  intro v
  haveI : Subsingleton C.W := finrank_zero_iff.mp (by
    have := C.rank
    omega : finrank K C.W = 0)
  rw [Subsingleton.elim v 0,map_zero]
  exact U.zero_mem

theorem fourth (d : finrank K V = 4)
    (a : h (E C 0) = E C 0) (b : h (F C 0) = F C 0)
    (p : h (E C 1) = F C 1) (q : h (F C 1) = - E C 1) : h^4 = 1 := by
  let U := LinearMap.ker ((h^4 : V ≃ₗ[K] V).toLinearMap - LinearMap.id)
  have u (x : V) : x ∈ U ↔ (h^4) x = x := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  ext z
  apply (u z).mp
  apply exhaust C d <;> rw [u] <;>
    simp only [show (4 : ℕ) = 1+1+1+1 from rfl,pow_succ,pow_zero,LinearEquiv.mul_apply,
      a,b,p,q,map_neg,neg_neg] <;> rfl

variable [Finite V] [Finite K]

theorem quarter (C : Chart O 2) (hi : PolarRange O) (r : Flat O) :
    ∃ h ∈ Recognition.Derived O, h (E C 0) = E C 0 ∧ h (F C 0) = F C 0 ∧
      h (E C 1) = F C 1 ∧ h (F C 1) = - E C 1 := by
  have k := SmallDegree.all_admit (SmallRank.planePair C 0) r 1
  have z := k.equation
  rw [map_one,one_mul] at z
  obtain ⟨a,m,u⟩ := Simplicity.long hi (singE C 1) k
  obtain ⟨b,n,v⟩ := Simplicity.long hi (singF C 1) k
  have p : a (E C 1) = E C 1 := by rw [u,EE,mul_zero,zero_smul,add_zero]
  have q : b (F C 1) = F C 1 := by rw [v,FF,mul_zero,zero_smul,add_zero]
  have t : a (F C 1) = F C 1 - E C 1 := by
    rw [u,EF,if_pos rfl,←z,one_mul,neg_smul,one_smul,sub_eq_add_neg]
  have w : b (E C 1) = E C 1 + F C 1 := by rw [v,FE,if_pos rfl,one_mul,one_smul]
  refine ⟨b*a*b,(Recognition.Derived O).mul_mem ((Recognition.Derived O).mul_mem n m) n,
    ?_,?_,?_,?_⟩
  · simp only [LinearEquiv.mul_apply,v _,FE,if_neg (by decide : (1 : Fin 2) ≠ 0),
      mul_zero,zero_smul,add_zero,u _,EE]
  · simp only [LinearEquiv.mul_apply,v _,FF,mul_zero,zero_smul,add_zero,u _,EF,
      if_neg (by decide : (1 : Fin 2) ≠ 0)]
  · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,w,map_add,p,t,add_sub_cancel,q]
  · rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,q,t,map_sub,q,w,sub_add_eq_sub_sub_swap,
      sub_self,zero_sub]

end QIso.Supplement.Pivot
