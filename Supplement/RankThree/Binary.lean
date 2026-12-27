import Supplement.RankThree.Spread
import Supplement.BinaryFour.Letters

/-!
# Separating an order-three isometry in the binary case

Multiply a shear on the first two positions by an isometry of
order three on the last plane. Its cube recovers the shear.
The cyclic shift then yields the full linear subgroup.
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

open BlockTest

theorem binary (q : Nat.card K = 2) (r : Reserved C g) (m : g ∈ Recognition.Derived O)
    (p : g^3 = 1) :
    ∃ x y : Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V),
      x.val ∈ H → y.val ∈ H → ContainsLinear C H ∧ g ∈ H := by
  let e : 3 ≤ 3 := le_rfl
  have i : site e 0 ≠ site e 2 := apart e (by decide)
  obtain ⟨A,f,w,_⟩ := Rotation.align K (finRotate 3) (first_edge e) i (apart e (by decide))
  let B := move K (first_edge e) 1
  have u : Rotation.Local (first_edge e) B := fun _ h _ => h 1
  have b : B^3 = B := by
    rw [pow_succ,sq]
    unfold B
    rw [Steinberg.add_move,BinaryFour.twice q,LinearPair.zero,one_mul]
  refine ⟨⟨_,linear_mem C e A⟩,⟨_,(Recognition.Derived O).mul_mem (linear_mem C e B) m⟩,?_⟩
  intro H a y
  change linear C B * g ∈ H at y
  have t := H.pow_mem y 3
  rw [(r.commutes (inside O m) e u).mul_pow,p,mul_one,←map_pow,b] at t
  have d : H.comap (linear C) = ⊤ := by
    apply SL.finish (cyclic (by decide : 2 ≤ 3)) (away e) w a (site e 0)
    intro z
    by_cases l : z = 0
    · rw [l,LinearPair.zero]
      exact Subgroup.one_mem _
    rw [binary_one q l]
    exact t
  exact ⟨start H C d,(H.mul_mem_cancel_left t).mp y⟩

end QIso.Supplement.RankThree
