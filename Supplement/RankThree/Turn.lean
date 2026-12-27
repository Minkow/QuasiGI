import Supplement.RankThree.Binary
import Supplement.BinaryFour.Swaps
import Supplement.SmallDegree.Central

/-!
# A rotation of the third binary plane

A product of the two endpoint transvections cycles the three
nonzero vectors of the plane. It fixes the first two pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankThree
open Module Submodule Subgroup Isometry PolarPair
open Polar hiding step
open Recognition Trim FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {C : Chart O 3} {i j k : Fin 3}
  {H : Subgroup (V ≃ₗ[K] V)} {g h : V ≃ₗ[K] V} {a b : K}

variable {x y : V}

theorem cube (q : Nat.card K = 2) (i : g x = x+y) (j : g y = x)
    (t : ∀ v, ∃ a b : K, g v = v + a • x + b • y) : g^3 = 1 := by
  have k : g (g x) = y := by rw [i,map_add,i,j,add_right_comm,BinaryFour.cancel q,zero_add]
  have m : g (g y) = x+y := by rw [j,i]
  apply LinearEquiv.ext
  intro v
  obtain ⟨a,b,r⟩ := t v
  change g (g (g v)) = v
  calc
    _ = (v + a • x + b • y) + a • g x + b • g y + a • g (g x) + b • g (g y) := by
      rw [r]
      simp only [map_add,map_smul]
      rw [r,map_add,map_add,map_smul,map_smul,r]
    _ = v + (a • x + a • x) + (a • y + a • y) + (b • x + b • x) + (b • y + b • y) := by
      rw [k,m,i,j,smul_add,smul_add]
      abel
    _ = v := by simp only [BinaryFour.cancel q,add_zero]

theorem turn [Finite V] [Finite K] (C : Chart O 3) (d : finrank K V = 6)
    (q : Nat.card K = 2) (f : Flat O) :
    ∃ g ∈ Recognition.Derived O, Reserved C g ∧ g^3 = 1 ∧
      g (E C 2) = E C 2 + F C 2 ∧ g (F C 2) = E C 2 := by
  have r : PolarRange O := .inl (by omega)
  have h := SmallDegree.all_admit (SmallRank.planePair C 2) f 1
  obtain ⟨u,a,s⟩ := Simplicity.long r (singE C 2) h
  obtain ⟨v,b,t⟩ := Simplicity.long r (singF C 2) h
  have i : (v*u) (E C 2) = E C 2 + F C 2 := by
    rw [LinearEquiv.mul_apply,s,EE,mul_zero,zero_smul,add_zero,t,FE,if_pos rfl,mul_one,one_smul]
  have j : (v*u) (F C 2) = E C 2 := by
    have e : -O.s.η = 1 := binary_one q (neg_ne_zero.mpr (eta_ne O))
    rw [LinearEquiv.mul_apply,s,EF,if_pos rfl,e,mul_one,one_smul,t,O.B.add,FF,FE,if_pos rfl,
      zero_add,mul_one,one_smul,add_right_comm,BinaryFour.cancel q,zero_add]
  refine ⟨v*u,(Recognition.Derived O).mul_mem b a,?_,cube q i j ?_,i,j⟩
  · intro k p
    have n : (2 : Fin 3) ≠ k := by omega
    constructor
    · rw [LinearEquiv.mul_apply,s,EE,mul_zero,zero_smul,add_zero,t,FE,if_neg n,
        mul_zero,zero_smul,add_zero]
    rw [LinearEquiv.mul_apply,s,EF,if_neg n,mul_zero,zero_smul,add_zero,t,FF,
      mul_zero,zero_smul,add_zero]
  intro w
  rw [LinearEquiv.mul_apply,t,s]
  exact ⟨_,_,rfl⟩

end QIso.Supplement.RankThree
